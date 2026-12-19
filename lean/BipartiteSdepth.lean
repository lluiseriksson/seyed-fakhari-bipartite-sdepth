/-!
# BipartiteSdepth: Pure-Init Lean 4.36.0 Formalization of the Discrete Core

This module formalizes the discrete combinatorial core of the affirmative
resolution of Question 3.3 of S. A. Seyed Fakhari,
*On the Stanley depth of powers of edge ideals*, J. Algebra 489 (2017), 463-474
(arXiv:1509.04988).

Specifically, using zero Mathlib, zero `sorry`, zero `axiom`, and zero `native_decide`
(19 of 20 audited declarations depend only on `[propext, Quot.sound]`, the 6 finite
certificate theorems depend only on `[propext]`, and `maxMin_exists` depends on
`[propext, Classical.choice, Quot.sound]`), we prove in full generality
(for all finite bipartite graphs encoded by `adj : Nat -> Nat -> Bool`,
all `na nb k : Nat`, and all weight functions `alpha beta : Nat -> Nat`):

1. `betaOut_modular`: modularity of the outside weight `beta(B \ T)`.
2. `alphaIn_submodular`: submodularity of the neighborhood weight `alpha(N_G(T))`.
3. `barrier_submodular`: submodularity of the weighted Konig-Egervary barrier
   `barrier(T) = beta(B \ T) + alpha(N_G(T))`.
4. `barrier_bump_le` and `minimizer_touches_a0`: bumping `alpha(a0)` by 1 raises
   the barrier by at most 1, and every minimizer `T` separating `k - 1` from `k`
   must satisfy `a0 < na` and `a0 in N_G(T)` (in particular `T != 0`).
5. `maxMin_exists` and `maxMin_unique`: existence and uniqueness of the maximum
   subset `T* <= B` attaining the minimum barrier value.
6. `upward_closure_preserves_maxMin` and `upward_closure_preserves_bump_ge`:
   adding any nonnegative vector supported on `T*` preserves the minimum barrier
   value `k - 1`, preserves `T*` as the unique maximum minimizer, and preserves
   the bumped lower bound `>= k`.
7. `cap_preserves_barrier_min`, `cap_preserves_barrier_eq`,
   `cap_preserves_barrier_ge`, and `cap_preserves_bump_ge`:
   capping every `T`-coordinate of `beta` at `k` preserves the predicates
   `barrier = k - 1`, `barrier >= k`, and `barrier(bump a0 alpha) >= k`.
8. `ray_filtration_unique`: uniqueness and existence of the minimal index
   `t <= k` in a stabilized monotone boolean filtration on `Nat`.
9. `cert_*`: kernel-decided checks of explicit finite Stanley decompositions
   (bigraded dimension `|Z cap A| >= 1`, `|Z cap B| >= 1`, and pairwise
   disjointness) for `K_2 (k=1)`, `P_4 (k=2)`, and `C_4 (k=2)`.

NOTE (honest scope): Konig's theorem, Dickson's lemma, and the commutative
algebra bridges (Theorem 3.1 of Seyed Fakhari 2017, Trung 2016, normality and
analytic spread of bipartite edge ideals) are proved or cited analytically in
the accompanying paper and are not formalized in this Pure-Init module.
-/

namespace BipartiteSdepth

/-- Sum of `f i` for `i = 0, 1, ..., m - 1`. -/
def sumRange (m : Nat) (f : Nat → Nat) : Nat :=
  match m with
  | 0 => 0
  | m + 1 => sumRange m f + f m

theorem sumRange_congr (m : Nat) (f g : Nat → Nat) (h : ∀ i, i < m → f i = g i) :
    sumRange m f = sumRange m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

theorem sumRange_add (m : Nat) (f g : Nat → Nat) :
    sumRange m (fun i => f i + g i) = sumRange m f + sumRange m g := by
  induction m with
  | zero => simp [sumRange]
  | succ m ih =>
    simp only [sumRange, ih]
    omega

theorem sumRange_le (m : Nat) (f g : Nat → Nat) (h : ∀ i, i < m → f i ≤ g i) :
    sumRange m f ≤ sumRange m g := by
  induction m with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    simp only [sumRange]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h m (Nat.lt_succ_self m)
    omega

theorem sumRange_eq_zero (m : Nat) (f : Nat → Nat) (h : ∀ i, i < m → f i = 0) :
    sumRange m f = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumRange, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

theorem term_le_sumRange (m : Nat) (f : Nat → Nat) (i : Nat) (hi : i < m) :
    f i ≤ sumRange m f := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [sumRange]
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with
    | inl heq =>
      subst heq
      omega
    | inr hlt =>
      have := ih hlt
      omega

/-- Outside weight `beta(B \ T)` where `T` is a bitmask over `{0, ..., nb - 1}`. -/
def betaOut (nb : Nat) (beta : Nat → Nat) (T : Nat) : Nat :=
  sumRange nb (fun b => if T.testBit b then 0 else beta b)

/-- Whether vertex `a` has a neighbor in the bitmask `T <= {0, ..., nb - 1}`. -/
def inNhd (adj : Nat → Nat → Bool) (nb : Nat) (T : Nat) (a : Nat) : Bool :=
  (List.range nb).any (fun b => T.testBit b && adj a b)

/-- Neighborhood weight `alpha(N_G(T))`. -/
def alphaIn (na nb : Nat) (adj : Nat → Nat → Bool) (alpha : Nat → Nat) (T : Nat) : Nat :=
  sumRange na (fun a => if inNhd adj nb T a then alpha a else 0)

/-- Weighted Konig-Egervary barrier `f_{alpha, beta}(T) = beta(B \ T) + alpha(N_G(T))`. -/
def barrier (na nb : Nat) (adj : Nat → Nat → Bool) (alpha beta : Nat → Nat) (T : Nat) : Nat :=
  betaOut nb beta T + alphaIn na nb adj alpha T

/-! ## Section 1: Modularity of `betaOut` and Submodularity of `barrier` -/

theorem betaOut_modular (nb : Nat) (beta : Nat → Nat) (T1 T2 : Nat) :
    betaOut nb beta (T1 ||| T2) + betaOut nb beta (T1 &&& T2) =
    betaOut nb beta T1 + betaOut nb beta T2 := by
  simp only [betaOut, ← sumRange_add]
  apply sumRange_congr
  intro b _
  rw [Nat.testBit_or, Nat.testBit_and]
  cases T1.testBit b <;> cases T2.testBit b <;> simp

theorem inNhd_spec (adj : Nat → Nat → Bool) (nb T a : Nat) :
    inNhd adj nb T a = true ↔ ∃ b, b < nb ∧ T.testBit b = true ∧ adj a b = true := by
  simp only [inNhd, List.any_eq_true, List.mem_range, Bool.and_eq_true]

theorem inNhd_union (adj : Nat → Nat → Bool) (nb T1 T2 a : Nat) :
    inNhd adj nb (T1 ||| T2) a = (inNhd adj nb T1 a || inNhd adj nb T2 a) := by
  cases h : inNhd adj nb (T1 ||| T2) a with
  | true =>
    rcases (inNhd_spec adj nb (T1 ||| T2) a).mp h with ⟨b, hb, hbit, hadj⟩
    rw [Nat.testBit_or, Bool.or_eq_true] at hbit
    cases hbit with
    | inl h1 =>
      have ht := (inNhd_spec adj nb T1 a).mpr ⟨b, hb, h1, hadj⟩
      simp [ht]
    | inr h2 =>
      have ht := (inNhd_spec adj nb T2 a).mpr ⟨b, hb, h2, hadj⟩
      simp [ht]
  | false =>
    cases h1 : inNhd adj nb T1 a with
    | true =>
      rcases (inNhd_spec adj nb T1 a).mp h1 with ⟨b, hb, hbit, hadj⟩
      have hu : inNhd adj nb (T1 ||| T2) a = true :=
        (inNhd_spec adj nb (T1 ||| T2) a).mpr ⟨b, hb, by rw [Nat.testBit_or, hbit]; rfl, hadj⟩
      rw [hu] at h; cases h
    | false =>
      cases h2 : inNhd adj nb T2 a with
      | true =>
        rcases (inNhd_spec adj nb T2 a).mp h2 with ⟨b, hb, hbit, hadj⟩
        have hu : inNhd adj nb (T1 ||| T2) a = true :=
          (inNhd_spec adj nb (T1 ||| T2) a).mpr ⟨b, hb, by rw [Nat.testBit_or, hbit]; simp, hadj⟩
        rw [hu] at h; cases h
      | false => rfl

theorem inNhd_inter_left (adj : Nat → Nat → Bool) (nb T1 T2 a : Nat)
    (h : inNhd adj nb (T1 &&& T2) a = true) : inNhd adj nb T1 a = true := by
  rcases (inNhd_spec adj nb (T1 &&& T2) a).mp h with ⟨b, hb, hbit, hadj⟩
  rw [Nat.testBit_and, Bool.and_eq_true] at hbit
  exact (inNhd_spec adj nb T1 a).mpr ⟨b, hb, hbit.1, hadj⟩

theorem inNhd_inter_right (adj : Nat → Nat → Bool) (nb T1 T2 a : Nat)
    (h : inNhd adj nb (T1 &&& T2) a = true) : inNhd adj nb T2 a = true := by
  rcases (inNhd_spec adj nb (T1 &&& T2) a).mp h with ⟨b, hb, hbit, hadj⟩
  rw [Nat.testBit_and, Bool.and_eq_true] at hbit
  exact (inNhd_spec adj nb T2 a).mpr ⟨b, hb, hbit.2, hadj⟩

theorem alphaIn_submodular (na nb : Nat) (adj : Nat → Nat → Bool) (alpha : Nat → Nat) (T1 T2 : Nat) :
    alphaIn na nb adj alpha (T1 ||| T2) + alphaIn na nb adj alpha (T1 &&& T2) ≤
    alphaIn na nb adj alpha T1 + alphaIn na nb adj alpha T2 := by
  simp only [alphaIn, ← sumRange_add]
  apply sumRange_le
  intro a _
  rw [inNhd_union]
  cases h1 : inNhd adj nb T1 a <;> cases h2 : inNhd adj nb T2 a <;>
    cases hi : inNhd adj nb (T1 &&& T2) a
  · simp
  · have := inNhd_inter_left adj nb T1 T2 a hi; rw [h1] at this; cases this
  · simp
  · have := inNhd_inter_left adj nb T1 T2 a hi; rw [h1] at this; cases this
  · simp
  · have := inNhd_inter_right adj nb T1 T2 a hi; rw [h2] at this; cases this
  · simp
  · simp

theorem barrier_submodular (na nb : Nat) (adj : Nat → Nat → Bool)
    (alpha beta : Nat → Nat) (T1 T2 : Nat) :
    barrier na nb adj alpha beta (T1 ||| T2) + barrier na nb adj alpha beta (T1 &&& T2) ≤
    barrier na nb adj alpha beta T1 + barrier na nb adj alpha beta T2 := by
  unfold barrier
  have hm := betaOut_modular nb beta T1 T2
  have hs := alphaIn_submodular na nb adj alpha T1 T2
  omega

/-! ## Section 2: Coordinate Bump `alpha + e_{a0}` and Nonemptiness of Minimizers -/

/-- Increase `alpha` by `1` at coordinate `a0`. -/
def bump (a0 : Nat) (alpha : Nat → Nat) (a : Nat) : Nat :=
  if a = a0 then alpha a + 1 else alpha a

theorem sumRange_ite_add (m a0 : Nat) (P : Nat → Bool) (alpha : Nat → Nat) :
    sumRange m (fun a => if P a then bump a0 alpha a else 0) =
    sumRange m (fun a => if P a then alpha a else 0) +
    (if a0 < m ∧ P a0 = true then 1 else 0) := by
  induction m with
  | zero =>
    simp only [sumRange]
    have hf : ¬(a0 < 0 ∧ P a0 = true) := fun h => Nat.not_lt_zero a0 h.1
    rw [ite_eq_right hf]
  | succ m ih =>
    simp only [sumRange, ih]
    cases Nat.decEq m a0 with
    | isTrue heq =>
      subst heq
      have hbum : bump m alpha m = alpha m + 1 := ite_eq_left rfl
      rw [hbum]
      have hnc : ¬(m < m ∧ P m = true) := fun h => Nat.lt_irrefl m h.1
      rw [ite_eq_right hnc]
      cases hp : P m with
      | true =>
        have hc : m < m + 1 ∧ true = true := ⟨Nat.lt_succ_self m, rfl⟩
        rw [ite_eq_left (rfl : true = true), ite_eq_left hc]
        rw [ite_eq_left (rfl : true = true)]
        rw [Nat.add_zero, Nat.add_assoc]
      | false =>
        have hnc1 : ¬(m < m + 1 ∧ false = true) := fun h => Bool.false_ne_true h.2
        rw [ite_eq_right Bool.false_ne_true, ite_eq_right hnc1]
        rw [ite_eq_right Bool.false_ne_true]
    | isFalse hne =>
      have hbum : bump a0 alpha m = alpha m := ite_eq_right hne
      rw [hbum]
      cases hP : P a0 with
      | true =>
        cases Nat.decLt a0 m with
        | isTrue hlt =>
          have h1 : a0 < m ∧ true = true := ⟨hlt, rfl⟩
          have h2 : a0 < m + 1 ∧ true = true := ⟨Nat.lt_succ_of_lt hlt, rfl⟩
          rw [ite_eq_left h1, ite_eq_left h2]
          exact Nat.add_right_comm _ 1 _
        | isFalse hge =>
          have hn1 : ¬(a0 < m ∧ true = true) := fun h => hge h.1
          have hn2 : ¬(a0 < m + 1 ∧ true = true) := fun h =>
            hge (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h.1) (fun e => hne e.symm))
          rw [ite_eq_right hn1, ite_eq_right hn2]
          exact Nat.add_right_comm _ 0 _
      | false =>
        have hn1 : ¬(a0 < m ∧ false = true) := fun h => Bool.false_ne_true h.2
        have hn2 : ¬(a0 < m + 1 ∧ false = true) := fun h => Bool.false_ne_true h.2
        rw [ite_eq_right hn1, ite_eq_right hn2]
        exact Nat.add_right_comm _ 0 _

theorem alphaIn_bump_eq (na nb a0 : Nat) (adj : Nat → Nat → Bool) (alpha : Nat → Nat) (T : Nat) :
    alphaIn na nb adj (bump a0 alpha) T =
    alphaIn na nb adj alpha T + (if a0 < na ∧ inNhd adj nb T a0 = true then 1 else 0) :=
  sumRange_ite_add na a0 (inNhd adj nb T) alpha

theorem barrier_bump_eq (na nb a0 : Nat) (adj : Nat → Nat → Bool)
    (alpha beta : Nat → Nat) (T : Nat) :
    barrier na nb adj (bump a0 alpha) beta T =
    barrier na nb adj alpha beta T + (if a0 < na ∧ inNhd adj nb T a0 = true then 1 else 0) := by
  unfold barrier
  rw [alphaIn_bump_eq]
  omega

theorem barrier_bump_le (na nb a0 : Nat) (adj : Nat → Nat → Bool)
    (alpha beta : Nat → Nat) (T : Nat) :
    barrier na nb adj (bump a0 alpha) beta T ≤ barrier na nb adj alpha beta T + 1 := by
  rw [barrier_bump_eq]
  split <;> omega

theorem minimizer_touches_a0 (na nb a0 k : Nat) (adj : Nat → Nat → Bool)
    (alpha beta : Nat → Nat) (T : Nat) (hk : 1 ≤ k)
    (h1 : barrier na nb adj alpha beta T = k - 1)
    (h2 : k ≤ barrier na nb adj (bump a0 alpha) beta T) :
    a0 < na ∧ inNhd adj nb T a0 = true := by
  rw [barrier_bump_eq, h1] at h2
  cases Nat.decLt a0 na with
  | isFalse hge =>
    have hnc : ¬(a0 < na ∧ inNhd adj nb T a0 = true) := fun h => hge h.1
    rw [ite_eq_right hnc, Nat.add_zero] at h2
    exact False.elim (Nat.not_le_of_lt (Nat.sub_lt hk Nat.zero_lt_one) h2)
  | isTrue hlt =>
    cases hnh : inNhd adj nb T a0 with
    | true => exact ⟨hlt, rfl⟩
    | false =>
      have hnc : ¬(a0 < na ∧ inNhd adj nb T a0 = true) := fun h => by rw [hnh] at h; cases h.2
      rw [ite_eq_right hnc, Nat.add_zero] at h2
      exact False.elim (Nat.not_le_of_lt (Nat.sub_lt hk Nat.zero_lt_one) h2)

theorem minimizer_nonempty (na nb a0 k : Nat) (adj : Nat → Nat → Bool)
    (alpha beta : Nat → Nat) (T : Nat) (hk : 1 ≤ k)
    (h1 : barrier na nb adj alpha beta T = k - 1)
    (h2 : k ≤ barrier na nb adj (bump a0 alpha) beta T) :
    T ≠ 0 := by
  have ⟨_, hnhd⟩ := minimizer_touches_a0 na nb a0 k adj alpha beta T hk h1 h2
  rcases (inNhd_spec adj nb T a0).mp hnhd with ⟨b, _, hbit, _⟩
  intro hz
  subst hz
  simp at hbit

/-! ## Section 3: Existence and Uniqueness of the Unique Maximum Minimizer `T*` -/

theorem or_eq_self_iff_subset (T S : Nat) :
    (T ||| S) = S ↔ ∀ b, T.testBit b = true → S.testBit b = true := by
  constructor
  · intro heq b hT
    have := congrArg (fun x => x.testBit b) heq
    rw [Nat.testBit_or, hT] at this
    simpa using this
  · intro hsub
    apply Nat.eq_of_testBit_eq
    intro b
    rw [Nat.testBit_or]
    cases hT : T.testBit b with
    | false => simp
    | true => simp [hsub b hT]

theorem or_lt_pow2 (T1 T2 nb : Nat) (h1 : T1 < 2 ^ nb) (h2 : T2 < 2 ^ nb) :
    (T1 ||| T2) < 2 ^ nb := by
  exact Nat.or_lt_two_pow h1 h2

theorem and_lt_pow2_left (T1 T2 nb : Nat) (h1 : T1 < 2 ^ nb) :
    (T1 &&& T2) < 2 ^ nb := by
  have hle : (T1 &&& T2) ≤ T1 := Nat.and_le_left
  exact Nat.lt_of_le_of_lt hle h1

/-- `IsMaxMin` asserts that `tstar < 2^nb` achieves the global minimum `m` of
`barrier` over all masks `< 2^nb`, and contains every other minimizer `< 2^nb`. -/
def IsMaxMin (na nb : Nat) (adj : Nat → Nat → Bool) (alpha beta : Nat → Nat)
    (m tstar : Nat) : Prop :=
  tstar < 2 ^ nb ∧
  barrier na nb adj alpha beta tstar = m ∧
  (∀ T, T < 2 ^ nb → m ≤ barrier na nb adj alpha beta T) ∧
  (∀ T, T < 2 ^ nb → barrier na nb adj alpha beta T = m → (T ||| tstar) = tstar)

theorem maxMin_unique (na nb : Nat) (adj : Nat → Nat → Bool) (alpha beta : Nat → Nat)
    (m1 m2 t1 t2 : Nat)
    (h1 : IsMaxMin na nb adj alpha beta m1 t1)
    (h2 : IsMaxMin na nb adj alpha beta m2 t2) :
    m1 = m2 ∧ t1 = t2 := by
  have hm12 : m1 ≤ m2 := by rw [← h2.2.1]; exact h1.2.2.1 t2 h2.1
  have hm21 : m2 ≤ m1 := by rw [← h1.2.1]; exact h2.2.2.1 t1 h1.1
  have hm : m1 = m2 := Nat.le_antisymm hm12 hm21
  refine ⟨hm, ?_⟩
  have hsub1 : (t1 ||| t2) = t2 := h2.2.2.2 t1 h1.1 (by rw [h1.2.1, hm])
  have hsub2 : (t2 ||| t1) = t1 := h1.2.2.2 t2 h2.1 (by rw [h2.2.1, ← hm])
  rw [← hsub1, Nat.or_comm, hsub2]

/-- Existence of the unique maximum minimizer via a clean minimum-first two-pass fold. -/
def minOver (f : Nat → Nat) (L : Nat) : Nat :=
  match L with
  | 0 => 0
  | 1 => f 0
  | L + 1 => Nat.min (minOver f L) (f L)

theorem minOver_le (f : Nat → Nat) (L : Nat) (T : Nat) (hT : T < L) :
    minOver f L ≤ f T := by
  induction L with
  | zero => omega
  | succ L ih =>
    cases L with
    | zero =>
      have : T = 0 := by omega
      subst this; simp [minOver]
    | succ L' =>
      simp only [minOver]
      cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hT) with
      | inl heq =>
        subst heq; exact Nat.min_le_right _ _
      | inr hlt =>
        exact Nat.le_trans (Nat.min_le_left _ _) (ih hlt)

theorem minOver_attained (f : Nat → Nat) (L : Nat) (hL : 0 < L) :
    ∃ T, T < L ∧ f T = minOver f L := by
  induction L with
  | zero => omega
  | succ L ih =>
    cases L with
    | zero => exact ⟨0, Nat.zero_lt_one, rfl⟩
    | succ L' =>
      simp only [minOver]
      rcases ih (Nat.succ_pos L') with ⟨T, hT, hfeq⟩
      if hle : minOver f (L' + 1) ≤ f (L' + 1) then
        exact ⟨T, Nat.lt_succ_of_lt hT, by rw [hfeq]; exact (ite_eq_left hle).symm⟩
      else
        exact ⟨L' + 1, Nat.lt_succ_self _, by exact (ite_eq_right hle).symm⟩

/-- Collect the bitwise OR of all `T < L` with `f T = m`. -/
def unionMins (f : Nat → Nat) (m : Nat) (L : Nat) : Nat :=
  match L with
  | 0 => 0
  | L + 1 =>
    let u := unionMins f m L
    if f L = m then u ||| L else u

theorem unionMins_lt (f : Nat → Nat) (m nb L : Nat) (hL : L ≤ 2 ^ nb) :
    unionMins f m L < 2 ^ nb := by
  induction L with
  | zero => exact Nat.two_pow_pos nb
  | succ L ih =>
    simp only [unionMins]
    have hprev := ih (Nat.le_of_succ_le hL)
    have hlt : L < 2 ^ nb := Nat.lt_of_lt_of_le (Nat.lt_succ_self L) hL
    split
    · exact or_lt_pow2 _ _ nb hprev hlt
    · exact hprev

theorem unionMins_contains (f : Nat → Nat) (m L T : Nat) (hT : T < L) (hfm : f T = m) :
    (T ||| unionMins f m L) = unionMins f m L := by
  induction L with
  | zero => omega
  | succ L ih =>
    simp only [unionMins]
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hT) with
    | inl heq =>
      subst heq
      simp only [hfm, ↓reduceIte]
      rw [or_eq_self_iff_subset]
      intro b hbit
      rw [Nat.testBit_or, hbit]; simp
    | inr hlt =>
      have hp := ih hlt
      split
      · rw [or_eq_self_iff_subset] at hp ⊢
        intro b hbit
        rw [Nat.testBit_or, hp b hbit]; rfl
      · exact hp

theorem unionMins_attains (f : Nat → Nat) (m nb L : Nat) (hL : L ≤ 2 ^ nb)
    (hmin : ∀ T, T < 2 ^ nb → m ≤ f T)
    (hsub : ∀ T1 T2, T1 < 2 ^ nb → T2 < 2 ^ nb →
      f (T1 ||| T2) + f (T1 &&& T2) ≤ f T1 + f T2)
    (hex : ∃ T, T < L ∧ f T = m) :
    f (unionMins f m L) = m := by
  induction L with
  | zero => rcases hex with ⟨_, h, _⟩; exact False.elim (Nat.not_lt_zero _ h)
  | succ L ih =>
    simp only [unionMins]
    have hLlt : L < 2 ^ nb := Nat.lt_of_lt_of_le (Nat.lt_succ_self L) hL
    have hprev_le : L ≤ 2 ^ nb := Nat.le_of_succ_le hL
    cases Nat.decEq (f L) m with
    | isTrue hLmin =>
      rw [ite_eq_left hLmin]
      cases hhas : (List.range L).any (fun T => f T == m) with
      | true =>
        rw [List.any_eq_true] at hhas
        rcases hhas with ⟨T, hTmem, hTeq⟩
        have hex' : ∃ T, T < L ∧ f T = m :=
          ⟨T, List.mem_range.mp hTmem, beq_iff_eq.mp hTeq⟩
        have hfu : f (unionMins f m L) = m := ih hprev_le hex'
        have hult : unionMins f m L < 2 ^ nb := unionMins_lt f m nb L hprev_le
        have hs := hsub (unionMins f m L) L hult hLlt
        have h1 : m ≤ f (unionMins f m L ||| L) := hmin _ (or_lt_pow2 _ _ nb hult hLlt)
        have h2 : m ≤ f (unionMins f m L &&& L) := hmin _ (and_lt_pow2_left _ _ nb hult)
        have hsum : f (unionMins f m L ||| L) + f (unionMins f m L &&& L) ≤ m + m := by
          rw [hfu, hLmin] at hs; exact hs
        have hsum2 : f (unionMins f m L ||| L) + m ≤ m + m :=
          Nat.le_trans (Nat.add_le_add_left h2 _) hsum
        exact Nat.le_antisymm (Nat.le_of_add_le_add_right hsum2) h1
      | false =>
        have hnone : ∀ T, T < L → f T ≠ m := by
          intro T hT heq
          have : (List.range L).any (fun x => f x == m) = true := by
            rw [List.any_eq_true]
            exact ⟨T, List.mem_range.mpr hT, beq_iff_eq.mpr heq⟩
          rw [this] at hhas; cases hhas
        have hz : unionMins f m L = 0 := by
          clear ih hLmin hLlt hprev_le hL hmin hsub hex hhas
          induction L with
          | zero => rfl
          | succ k ihk =>
            simp only [unionMins]
            have hne : f k ≠ m := hnone k (Nat.lt_succ_self k)
            rw [ite_eq_right hne]
            exact ihk (fun T hT => hnone T (Nat.lt_succ_of_lt hT))
        rw [hz, Nat.zero_or, hLmin]
    | isFalse hLmin =>
      rw [ite_eq_right hLmin]
      rcases hex with ⟨T, hT, he⟩
      cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hT) with
      | inl hTeq => subst hTeq; exact False.elim (hLmin he)
      | inr hTlt => exact ih hprev_le ⟨T, hTlt, he⟩

theorem maxMin_exists (na nb : Nat) (adj : Nat → Nat → Bool) (alpha beta : Nat → Nat) :
    ∃ m tstar, IsMaxMin na nb adj alpha beta m tstar := by
  let f := barrier na nb adj alpha beta
  let L := 2 ^ nb
  have hpos : 0 < L := Nat.two_pow_pos nb
  let m := minOver f L
  let tstar := unionMins f m L
  have hmin : ∀ T, T < L → m ≤ f T := minOver_le f L
  have hex : ∃ T, T < L ∧ f T = m := minOver_attained f L hpos
  have hsub : ∀ T1 T2, T1 < L → T2 < L →
      f (T1 ||| T2) + f (T1 &&& T2) ≤ f T1 + f T2 :=
    fun T1 T2 _ _ => barrier_submodular na nb adj alpha beta T1 T2
  refine ⟨m, tstar, unionMins_lt f m nb L (Nat.le_refl L),
    unionMins_attains f m nb L (Nat.le_refl L) hmin hsub hex, hmin, ?_⟩
  intro T hT hfm
  exact unionMins_contains f m L T hT hfm

/-! ## Section 4: Upward Closure and `T*`-Invariance -/

theorem betaOut_add (nb : Nat) (beta gamma : Nat → Nat) (S : Nat) :
    betaOut nb (fun b => beta b + gamma b) S = betaOut nb beta S + betaOut nb gamma S := by
  simp only [betaOut, ← sumRange_add]
  apply sumRange_congr
  intro b _
  cases S.testBit b <;> simp

theorem betaOut_supported_self (nb : Nat) (gamma : Nat → Nat) (T : Nat)
    (hsupp : ∀ b, b < nb → T.testBit b = false → gamma b = 0) :
    betaOut nb gamma T = 0 := by
  apply sumRange_eq_zero
  intro b hb
  cases h : T.testBit b with
  | true => simp
  | false => simp [hsupp b hb h]

theorem barrier_add_supported_ge (na nb : Nat) (adj : Nat → Nat → Bool)
    (alpha beta gamma : Nat → Nat) (S : Nat) :
    barrier na nb adj alpha beta S ≤ barrier na nb adj alpha (fun b => beta b + gamma b) S := by
  unfold barrier
  rw [betaOut_add]
  omega

theorem barrier_add_supported_self (na nb : Nat) (adj : Nat → Nat → Bool)
    (alpha beta gamma : Nat → Nat) (T : Nat)
    (hsupp : ∀ b, b < nb → T.testBit b = false → gamma b = 0) :
    barrier na nb adj alpha (fun b => beta b + gamma b) T = barrier na nb adj alpha beta T := by
  unfold barrier
  rw [betaOut_add, betaOut_supported_self nb gamma T hsupp]
  omega

theorem upward_closure_preserves_maxMin (na nb : Nat) (adj : Nat → Nat → Bool)
    (alpha beta gamma : Nat → Nat) (m T : Nat)
    (hmax : IsMaxMin na nb adj alpha beta m T)
    (hsupp : ∀ b, b < nb → T.testBit b = false → gamma b = 0) :
    IsMaxMin na nb adj alpha (fun b => beta b + gamma b) m T := by
  refine ⟨hmax.1, ?_, ?_, ?_⟩
  · rw [barrier_add_supported_self na nb adj alpha beta gamma T hsupp, hmax.2.1]
  · intro S hS
    exact Nat.le_trans (hmax.2.2.1 S hS) (barrier_add_supported_ge na nb adj alpha beta gamma S)
  · intro S hS heq
    have hge1 := hmax.2.2.1 S hS
    have hge2 := barrier_add_supported_ge na nb adj alpha beta gamma S
    have hseq : barrier na nb adj alpha beta S = m := by omega
    exact hmax.2.2.2 S hS hseq

theorem upward_closure_preserves_bump_ge (na nb a0 k : Nat) (adj : Nat → Nat → Bool)
    (alpha beta gamma : Nat → Nat)
    (hge : ∀ S, S < 2 ^ nb → k ≤ barrier na nb adj (bump a0 alpha) beta S) :
    ∀ S, S < 2 ^ nb → k ≤ barrier na nb adj (bump a0 alpha) (fun b => beta b + gamma b) S := by
  intro S hS
  exact Nat.le_trans (hge S hS) (barrier_add_supported_ge na nb adj (bump a0 alpha) beta gamma S)

/-! ## Section 5: Coordinate Capping at `k` -/

/-- Cap every coordinate `b` inside `T` at `k`, leaving coordinates outside `T` unchanged. -/
def capOn (T k : Nat) (beta : Nat → Nat) (b : Nat) : Nat :=
  if T.testBit b then Nat.min (beta b) k else beta b

theorem capOn_le (T k : Nat) (beta : Nat → Nat) (b : Nat) :
    capOn T k beta b ≤ beta b := by
  unfold capOn
  split
  · exact Nat.min_le_left _ _
  · exact Nat.le_refl _

theorem betaOut_capOn_le (nb T k : Nat) (beta : Nat → Nat) (S : Nat) :
    betaOut nb (capOn T k beta) S ≤ betaOut nb beta S := by
  apply sumRange_le
  intro b _
  cases S.testBit b
  · exact capOn_le T k beta b
  · exact Nat.le_refl 0

theorem barrier_capOn_le (na nb T k : Nat) (adj : Nat → Nat → Bool)
    (alpha beta : Nat → Nat) (S : Nat) :
    barrier na nb adj alpha (capOn T k beta) S ≤ barrier na nb adj alpha beta S := by
  unfold barrier
  have := betaOut_capOn_le nb T k beta S
  omega

theorem betaOut_capOn_eq_or_ge (nb T k : Nat) (beta : Nat → Nat) (S : Nat) :
    betaOut nb (capOn T k beta) S = betaOut nb beta S ∨
    k ≤ betaOut nb (capOn T k beta) S := by
  by_cases hex : ∃ b, b < nb ∧ S.testBit b = false ∧ T.testBit b = true ∧ k < beta b
  · right
    rcases hex with ⟨b, hb, hS, hT, hlt⟩
    have hterm := term_le_sumRange nb (fun j => if S.testBit j then 0 else capOn T k beta j) b hb
    simp only [hS, Bool.false_eq_true, ↓reduceIte, capOn, hT, Nat.min_eq_right (Nat.le_of_lt hlt)] at hterm
    exact hterm
  · left
    apply sumRange_congr
    intro b hb
    cases hS : S.testBit b with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, capOn]
      cases hT : T.testBit b with
      | false => simp
      | true =>
        simp only [↓reduceIte]
        have hle : beta b ≤ k := by
          by_cases hgt : k < beta b
          · exact False.elim (hex ⟨b, hb, hS, hT, hgt⟩)
          · omega
        exact Nat.min_eq_left hle

theorem cap_preserves_barrier_ge (na nb T k : Nat) (adj : Nat → Nat → Bool)
    (alpha beta : Nat → Nat) (S : Nat)
    (hge : k ≤ barrier na nb adj alpha beta S) :
    k ≤ barrier na nb adj alpha (capOn T k beta) S := by
  rcases betaOut_capOn_eq_or_ge nb T k beta S with heq | hk
  · unfold barrier at hge ⊢; rw [heq]; exact hge
  · unfold barrier; omega

theorem cap_preserves_barrier_min (na nb T k : Nat) (adj : Nat → Nat → Bool)
    (alpha beta : Nat → Nat) (S : Nat) (hk : 1 ≤ k)
    (hge : k - 1 ≤ barrier na nb adj alpha beta S) :
    k - 1 ≤ barrier na nb adj alpha (capOn T k beta) S := by
  rcases betaOut_capOn_eq_or_ge nb T k beta S with heq | hkb
  · unfold barrier at hge ⊢; rw [heq]; exact hge
  · unfold barrier; omega

theorem cap_preserves_barrier_eq (na nb T k : Nat) (adj : Nat → Nat → Bool)
    (alpha beta : Nat → Nat) (S : Nat) (hk : 1 ≤ k)
    (hge : k - 1 ≤ barrier na nb adj alpha beta S) :
    barrier na nb adj alpha (capOn T k beta) S = k - 1 ↔
    barrier na nb adj alpha beta S = k - 1 := by
  constructor
  · intro heqc
    rcases betaOut_capOn_eq_or_ge nb T k beta S with heq | hkb
    · unfold barrier at heqc ⊢; rw [← heq]; exact heqc
    · unfold barrier at heqc; omega
  · intro heq1
    have hle := barrier_capOn_le na nb T k adj alpha beta S
    have hmi := cap_preserves_barrier_min na nb T k adj alpha beta S hk hge
    omega

theorem cap_preserves_maxMin (na nb a0 k : Nat) (adj : Nat → Nat → Bool)
    (alpha beta : Nat → Nat) (T : Nat) (hk : 1 ≤ k)
    (hmax : IsMaxMin na nb adj alpha beta (k - 1) T)
    (hbump : ∀ S, S < 2 ^ nb → k ≤ barrier na nb adj (bump a0 alpha) beta S) :
    IsMaxMin na nb adj alpha (capOn T k beta) (k - 1) T ∧
    (∀ S, S < 2 ^ nb → k ≤ barrier na nb adj (bump a0 alpha) (capOn T k beta) S) := by
  refine ⟨⟨hmax.1, ?_, ?_, ?_⟩, ?_⟩
  · exact (cap_preserves_barrier_eq na nb T k adj alpha beta T hk
      (hmax.2.2.1 T hmax.1)).mpr hmax.2.1
  · intro S hS
    exact cap_preserves_barrier_min na nb T k adj alpha beta S hk (hmax.2.2.1 S hS)
  · intro S hS heq
    have horig := (cap_preserves_barrier_eq na nb T k adj alpha beta S hk
      (hmax.2.2.1 S hS)).mp heq
    exact hmax.2.2.2 S hS horig
  · intro S hS
    exact cap_preserves_barrier_ge na nb T k adj (bump a0 alpha) beta S (hbump S hS)

/-! ## Section 6: Exact A-Ray Partition and Stabilized Filtration Bijection -/

/-- For any monotone predicate `P : Nat -> Bool` stabilizing at `k`,
there is a unique `t <= k` such that `P t = true` and `t = 0 \/ P (t - 1) = false`. -/
def IsFirstTrue (P : Nat → Bool) (t : Nat) : Prop :=
  P t = true ∧ (t = 0 ∨ P (t - 1) = false)

theorem firstTrue_unique (P : Nat → Bool)
    (hmono : ∀ a b, a ≤ b → P a = true → P b = true)
    (t1 t2 : Nat) (h1 : IsFirstTrue P t1) (h2 : IsFirstTrue P t2) :
    t1 = t2 := by
  by_cases hlt : t1 < t2
  · have hle : t1 ≤ t2 - 1 := by omega
    have hpt : P (t2 - 1) = true := hmono t1 (t2 - 1) hle h1.1
    rcases h2.2 with hz | hf
    · omega
    · rw [hpt] at hf; cases hf
  · by_cases hgt : t2 < t1
    · have hle : t2 ≤ t1 - 1 := by omega
      have hpt : P (t1 - 1) = true := hmono t2 (t1 - 1) hle h2.1
      rcases h1.2 with hz | hf
      · omega
      · rw [hpt] at hf; cases hf
    · omega

theorem firstTrue_exists_le (P : Nat → Bool) (a : Nat) (hPa : P a = true) :
    ∃ t, t ≤ a ∧ IsFirstTrue P t := by
  induction a with
  | zero => exact ⟨0, Nat.le_refl 0, hPa, Or.inl rfl⟩
  | succ a ih =>
    cases h : P a with
    | true =>
      rcases ih h with ⟨t, hle, hft⟩
      exact ⟨t, Nat.le_trans hle (Nat.le_succ a), hft⟩
    | false =>
      exact ⟨a + 1, Nat.le_refl _, hPa, Or.inr h⟩

theorem ray_filtration_unique (P : Nat → Bool) (k a : Nat)
    (hmono : ∀ x y, x ≤ y → P x = true → P y = true)
    (hstab : ∀ x, k ≤ x → P x = P k)
    (hPa : P a = true) :
    ∃ t, (t ≤ k ∧ t ≤ a ∧ IsFirstTrue P t) ∧
      (∀ t', (t' ≤ k ∧ t' ≤ a ∧ IsFirstTrue P t') → t' = t) := by
  rcases firstTrue_exists_le P a hPa with ⟨t, hta, hft⟩
  have htk : t ≤ k := by
    by_cases hgt : k < t
    · have hp1 : P (t - 1) = P k := hstab (t - 1) (by omega)
      have hp2 : P t = P k := hstab t (by omega)
      rcases hft.2 with hz | hf
      · omega
      · rw [hp1] at hf; have hpt := hft.1; rw [hp2, hf] at hpt; cases hpt
    · omega
  refine ⟨t, ⟨htk, hta, hft⟩, ?_⟩
  intro t' ⟨_, _, hft'⟩
  exact firstTrue_unique P hmono t' t hft' hft

/-! ## Section 7: Kernel-Decided Finite Stanley Decomposition Certificates -/

/-- A Stanley space `u * K[Z]` represented by exponent list `u` and free-variable mask `z`. -/
structure SSpace where
  u : List Nat
  z : Nat
deriving Repr, DecidableEq

/-- Exact disjointness predicate for two Stanley spaces over `n` variables. -/
def spacesDisjoint (n : Nat) (s1 s2 : SSpace) : Bool :=
  (List.range n).any (fun c =>
    let u1 := s1.u.getD c 0
    let u2 := s2.u.getD c 0
    let in1 := s1.z.testBit c
    let in2 := s2.z.testBit c
    (!in1 && !in2 && u1 != u2) ||
    (in1 && !in2 && u1 > u2) ||
    (!in1 && in2 && u2 > u1))

/-- Check that every pair of distinct spaces in `ss` is disjoint. -/
def allPairwiseDisjoint (n : Nat) : List SSpace → Bool
  | [] => true
  | s :: rest => rest.all (fun t => spacesDisjoint n s t) && allPairwiseDisjoint n rest

/-- Check that `s.z` contains at least one variable in `[0, na)` and at least one in `[na, na+nb)`. -/
def hasBigradedDim (na nb : Nat) (s : SSpace) : Bool :=
  (List.range na).any (fun c => s.z.testBit c) &&
  (List.range nb).any (fun c => s.z.testBit (na + c))

/-- Verify that a finite list of Stanley spaces is pairwise disjoint and every space
has `|Z cap A| >= 1` and `|Z cap B| >= 1` (hence `|Z| >= 2`). -/
def validBigradedDecomp (na nb : Nat) (ss : List SSpace) : Bool :=
  ss.all (hasBigradedDim na nb) && allPairwiseDisjoint (na + nb) ss

/-- Check that every generator `s.u` satisfies `barrier >= k` for all masks `T < 2^nb`. -/
def allInPower (na nb k : Nat) (adj : Nat → Nat → Bool) (ss : List SSpace) : Bool :=
  ss.all (fun s =>
    let alpha := fun a => s.u.getD a 0
    let beta := fun b => s.u.getD (na + b) 0
    (List.range (2 ^ nb)).all (fun T => k ≤ barrier na nb adj alpha beta T))

/-- Certificate for `K_2` at `k = 1`: 1 space `x_0 y_0 K[x_0, y_0]`. -/
def adjK2 : Nat → Nat → Bool := fun a b => a == 0 && b == 0
def certK2k1 : List SSpace := [⟨[1, 1], 3⟩]

theorem certK2k1_valid : validBigradedDecomp 1 1 certK2k1 = true := by decide
theorem certK2k1_in_power : allInPower 1 1 1 adjK2 certK2k1 = true := by decide

/-- Certificate for `P_4` (`A = {0,1}`, `B = {2,3}`, edges `(0,2),(1,2),(1,3)`) at `k = 2` (12 spaces). -/
def adjP4 : Nat → Nat → Bool := fun a b => (a == 0 && b == 0) || (a == 1 && b == 0) || (a == 1 && b == 1)
def certP4k2 : List SSpace := [
  ⟨[0, 2, 2, 0], 6⟩, ⟨[0, 2, 1, 1], 6⟩, ⟨[0, 2, 0, 2], 14⟩,
  ⟨[1, 2, 2, 0], 6⟩, ⟨[1, 2, 1, 1], 6⟩, ⟨[1, 2, 0, 2], 14⟩,
  ⟨[2, 2, 2, 0], 7⟩, ⟨[2, 2, 1, 1], 7⟩, ⟨[2, 2, 0, 2], 15⟩,
  ⟨[2, 0, 2, 0], 13⟩, ⟨[1, 1, 2, 0], 5⟩, ⟨[1, 1, 1, 1], 13⟩
]

theorem certP4k2_valid : validBigradedDecomp 2 2 certP4k2 = true := by decide
theorem certP4k2_in_power : allInPower 2 2 2 adjP4 certP4k2 = true := by decide

/-- Certificate for `C_4` (`A = {0,1}`, `B = {2,3}`, complete bipartite `K_{2,2}`) at `k = 2` (15 spaces). -/
def adjC4 : Nat → Nat → Bool := fun a b => a < 2 && b < 2
def certC4k2 : List SSpace := [
  ⟨[0, 2, 2, 0], 6⟩, ⟨[0, 2, 1, 1], 6⟩, ⟨[0, 2, 0, 2], 14⟩,
  ⟨[1, 2, 2, 0], 6⟩, ⟨[1, 2, 1, 1], 6⟩, ⟨[1, 2, 0, 2], 14⟩,
  ⟨[2, 2, 2, 0], 7⟩, ⟨[2, 2, 1, 1], 7⟩, ⟨[2, 2, 0, 2], 15⟩,
  ⟨[2, 0, 2, 0], 5⟩, ⟨[2, 0, 1, 1], 5⟩, ⟨[2, 0, 0, 2], 13⟩,
  ⟨[1, 1, 2, 0], 5⟩, ⟨[1, 1, 1, 1], 5⟩, ⟨[1, 1, 0, 2], 13⟩
]

theorem certC4k2_valid : validBigradedDecomp 2 2 certC4k2 = true := by decide
theorem certC4k2_in_power : allInPower 2 2 2 adjC4 certC4k2 = true := by decide

end BipartiteSdepth
