import Mathlib

/-! # Circular CORDIC rotation–scaling bounds

Exact and approximate squared gains, finite codebooks, and closed residue-class bounds. The general primitive-divisor result is conditional; the closed bound does not require it. -/

namespace CordicBound

/-- A truncated sum of integer valuations, with natural multiplicities. -/
def valSum (v : ℕ → ℕ → ℤ) (c : ℕ → ℕ) (q : ℕ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => valSum v c q n + (c n : ℤ) * v q n

lemma valSum_zero (v : ℕ → ℕ → ℤ) (c : ℕ → ℕ) (q n : ℕ)
    (h : ∀ i < n, v q i = 0) : valSum v c q n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hprev : ∀ i < n, v q i = 0 := by
      intro i hi
      exact h i (by omega)
    have hn : v q n = 0 := h n (by omega)
    simp [valSum, ih hprev, hn]

/-- A triangular family of separating valuations determines all multiplicities.
    Bang–Zsigmondy supplies such valuations for the CORDIC squared gains. -/
theorem triangular_unique (v : ℕ → ℕ → ℤ) (c d : ℕ → ℕ)
    (hz : ∀ q i, i < q → v q i = 0)
    (hnz : ∀ q, v q q ≠ 0) (n : ℕ)
    (heq : ∀ q < n, valSum v c q n = valSum v d q n) :
    ∀ i < n, c i = d i := by
  induction n with
  | zero =>
    intro i hi
    omega
  | succ n ih =>
    have hc : valSum v c n n = 0 :=
      valSum_zero v c n n (fun i hi => hz n i hi)
    have hd : valSum v d n n = 0 :=
      valSum_zero v d n n (fun i hi => hz n i hi)
    have hlast := heq n (by omega)
    simp only [valSum, hc, hd, zero_add] at hlast
    have hmul : ((c n : ℤ) - (d n : ℤ)) * v n n = 0 := by
      rw [sub_mul, hlast, sub_self]
    have hint : (c n : ℤ) = (d n : ℤ) := by
      rcases mul_eq_zero.mp hmul with h | h
      · exact sub_eq_zero.mp h
      · exact (hnz n h).elim
    have hn : c n = d n := by exact_mod_cast hint
    have hprev : ∀ q < n, valSum v c q n = valSum v d q n := by
      intro q hq
      have hh := heq q (by omega)
      simp only [valSum, hn] at hh
      exact add_right_cancel hh
    intro i hi
    by_cases h : i = n
    · simpa [h] using hn
    · exact ih hprev i (by omega)

/-- Codewords: gain index and m direction bits, padded when necessary. -/
abbrev Code (L m : ℕ) := Fin L × (Fin m → Bool)

/-- The pigeonhole step, for arbitrary separated target points. -/
theorem separated_bound (N L m : ℕ) (target : Fin N → ℝ)
    (angle : Code L m → ℝ) (eps : ℝ)
    (sep : ∀ i j, i ≠ j → 2 * eps < |target i - target j|)
    (cover : ∀ i, ∃ w, |target i - angle w| ≤ eps) :
    N ≤ L * 2^m := by
  classical
  choose f hf using cover
  have inj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hi := hf i
    have hj := hf j
    rw [← hij] at hj
    have ht : |target i - target j| ≤ 2 * eps := by
      calc
        |target i - target j| =
            |(target i - angle (f i)) + (angle (f i) - target j)| := by
              congr 1; ring
        _ ≤ |target i - angle (f i)| + |angle (f i) - target j| :=
              abs_add_le _ _
        _ ≤ 2 * eps := by
              rw [abs_sub_comm (angle (f i)) (target j)]
              linarith
    exact (not_lt_of_ge ht) (sep i j hne)
  simpa [Code, Fintype.card_prod, Fintype.card_fun] using
    (Fintype.card_le_of_injective f inj)

/-- N separated targets on [0, 2N]; the error tolerance is one. -/
noncomputable def grid (N : ℕ) (i : Fin N) : ℝ :=
  2 * (i.val : ℝ) + (i.val : ℝ) / (N : ℝ)

lemma grid_mem (N : ℕ) (i : Fin N) :
    0 ≤ grid N i ∧ grid N i ≤ 2 * (N : ℝ) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have hi : (i.val : ℝ) + 1 ≤ (N : ℝ) := by
    exact_mod_cast (Nat.succ_le_of_lt i.isLt)
  have h0 : (0 : ℝ) ≤ i.val := by positivity
  have hdiv : (i.val : ℝ) / (N : ℝ) ≤ 1 := by
    apply (div_le_iff₀ hN).2
    linarith
  unfold grid
  constructor
  · positivity
  · linarith

lemma grid_ordered_gap (N : ℕ) (i j : Fin N) (h : i.val < j.val) :
    2 < grid N j - grid N i := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_lt_of_lt j.isLt)
  have hij : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast h
  have hstep : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by
    exact_mod_cast (Nat.succ_le_of_lt h)
  have hd := (div_lt_div_iff_of_pos_right hN).2 hij
  unfold grid
  linarith

lemma grid_separated (N : ℕ) (i j : Fin N) (hne : i ≠ j) :
    2 * (1 : ℝ) < |grid N i - grid N j| := by
  have hv : i.val ≠ j.val := by
    intro h
    exact hne (Fin.ext h)
  rcases lt_or_gt_of_ne hv with h | h
  · have hg := grid_ordered_gap N i j h
    rw [abs_sub_comm (grid N i) (grid N j), abs_of_pos (by linarith : 0 < grid N j - grid N i)]
    linarith
  · have hg := grid_ordered_gap N j i h
    rw [abs_of_pos (by linarith : 0 < grid N i - grid N j)]
    linarith

/-- Main numerical bound in scaled coordinates. An angle theta in [-1,1]
    is mapped to N*(theta+1), where N=2^p, so error 2^(-p) becomes one. -/
theorem rotation_scaling_bound (p L m : ℕ)
    (angle : Code L m → ℝ)
    (cover : ∀ x : ℝ, 0 ≤ x → x ≤ 2 * ((2^p : ℕ) : ℝ) →
      ∃ w, |x - angle w| ≤ 1) :
    2^p ≤ L * 2^m := by
  apply separated_bound (2^p) L m (grid (2^p)) angle 1
  · exact grid_separated (2^p)
  · intro i
    exact cover (grid (2^p) i) (grid_mem (2^p) i).1 (grid_mem (2^p) i).2

/-- Concrete consequences of the arithmetic bound. -/
example (L : ℕ) (h : 2^32 ≤ L * 2^16) : 65536 ≤ L := by
  norm_num at h
  omega

example (L : ℕ) (h : 2^32 ≤ L * 2^8) : 16777216 ≤ L := by
  norm_num at h
  omega

#print axioms triangular_unique
#print axioms rotation_scaling_bound

end CordicBound

namespace CordicBound

/-- The rational square of a single exact circular CORDIC gain. -/
def gainSq (i : ℕ) : ℚ :=
  ((4 ^ i + 1 : ℕ) : ℚ) / ((4 ^ i : ℕ) : ℚ)

lemma gainSq_ne_zero (i : ℕ) : gainSq i ≠ 0 := by
  unfold gainSq
  positivity

/-- Exact squared gain of the multiplicity profile truncated at n. -/
def gainProduct (c : ℕ → ℕ) : ℕ → ℚ
  | 0 => 1
  | n + 1 => gainProduct c n * gainSq n ^ c n

lemma gainProduct_ne_zero (c : ℕ → ℕ) (n : ℕ) :
    gainProduct c n ≠ 0 := by
  induction n with
  | zero => simp [gainProduct]
  | succ n ih =>
    exact mul_ne_zero ih (pow_ne_zero _ (gainSq_ne_zero n))

/-- The abstract valuation sum is the actual p-adic valuation of the gain. -/
lemma gainProduct_val (prime c : ℕ → ℕ) (q n : ℕ)
    [Fact (Nat.Prime (prime q))] :
    padicValRat (prime q) (gainProduct c n) =
      valSum (fun j i => padicValRat (prime j) (gainSq i)) c q n := by
  induction n with
  | zero => simp [gainProduct, valSum]
  | succ n ih =>
    rw [gainProduct, padicValRat.mul (gainProduct_ne_zero c n)
      (pow_ne_zero _ (gainSq_ne_zero n)), padicValRat.pow, ih, valSum]

/-- Explicit numerator/denominator valuation formula. -/
lemma gainSq_val_formula (q i : ℕ) [Fact (Nat.Prime q)] :
    padicValRat q (gainSq i) =
      padicValRat q ((4 ^ i + 1 : ℕ) : ℚ) -
      padicValRat q ((4 ^ i : ℕ) : ℚ) := by
  unfold gainSq
  apply padicValRat.div
  · positivity
  · positivity

/-- No divisibility of either numerator or denominator means zero valuation. -/
lemma gainSq_val_zero (q i : ℕ) [Fact (Nat.Prime q)]
    (ha : ¬ q ∣ 4 ^ i + 1) (hb : ¬ q ∣ 4 ^ i) :
    padicValRat q (gainSq i) = 0 := by
  rw [gainSq_val_formula, padicValRat.of_nat, padicValRat.of_nat]
  simp [multiplicity_eq_zero_of_not_dvd ha, multiplicity_eq_zero_of_not_dvd hb]

/-- A prime dividing the numerator but not the denominator separates the gain. -/
lemma gainSq_val_ne_zero (q i : ℕ) [Fact (Nat.Prime q)]
    (ha : q ∣ 4 ^ i + 1) (hb : ¬ q ∣ 4 ^ i) :
    padicValRat q (gainSq i) ≠ 0 := by
  have hnum : (4 ^ i + 1 : ℕ) ≠ 0 := by positivity
  rw [gainSq_val_formula, padicValRat.of_nat, padicValRat.of_nat]
  have h := (dvd_iff_multiplicity_ne_zero hnum).mp ha
  simpa [multiplicity_eq_zero_of_not_dvd hb] using h

/-- Actual rational gain uniqueness, given primitive-prime witnesses up to n.
    Only the existence of these witnesses depends on number theory. -/
theorem gain_unique_of_witnesses (prime c d : ℕ → ℕ) (n : ℕ)
    (hp : ∀ j < n, Nat.Prime (prime j))
    (hdiag : ∀ j < n, (prime j ∣ 4 ^ j + 1) ∧ ¬ prime j ∣ 4 ^ j)
    (hzero : ∀ j < n, ∀ i < j,
      (¬ prime j ∣ 4 ^ i + 1) ∧ ¬ prime j ∣ 4 ^ i)
    (heq : gainProduct c n = gainProduct d n) :
    ∀ i < n, c i = d i := by
  induction n with
  | zero =>
    intro i hi
    omega
  | succ n ih =>
    let : Fact (Nat.Prime (prime n)) := ⟨hp n (by omega)⟩
    let v : ℕ → ℕ → ℤ := fun j i => padicValRat (prime j) (gainSq i)
    have hz : ∀ i < n, v n i = 0 := by
      intro i hi
      have hh := hzero n (by omega) i hi
      exact gainSq_val_zero (prime n) i hh.1 hh.2
    have hd := hdiag n (by omega)
    have hnz : v n n ≠ 0 := gainSq_val_ne_zero (prime n) n hd.1 hd.2
    have hc0 := valSum_zero v c n n hz
    have hd0 := valSum_zero v d n n hz
    have hv : valSum v c n (n + 1) = valSum v d n (n + 1) := by
      change valSum (fun j i => padicValRat (prime j) (gainSq i)) c n (n + 1) =
        valSum (fun j i => padicValRat (prime j) (gainSq i)) d n (n + 1)
      rw [← gainProduct_val prime c n (n + 1),
        ← gainProduct_val prime d n (n + 1), heq]
    simp only [valSum, hc0, hd0, zero_add] at hv
    have hmul : ((c n : ℤ) - (d n : ℤ)) * v n n = 0 := by
      rw [sub_mul, hv, sub_self]
    have hint : (c n : ℤ) = (d n : ℤ) := by
      rcases mul_eq_zero.mp hmul with h | h
      · exact sub_eq_zero.mp h
      · exact (hnz h).elim
    have hn : c n = d n := by exact_mod_cast hint
    have hprev : gainProduct c n = gainProduct d n := by
      simp only [gainProduct, hn] at heq
      exact mul_right_cancel₀ (pow_ne_zero (d n) (gainSq_ne_zero n)) heq
    intro i hi
    by_cases h : i = n
    · simpa [h] using hn
    · exact ih (fun j hj => hp j (by omega))
        (fun j hj => hdiag j (by omega))
        (fun j hj k hk => hzero j (by omega) k hk) hprev i (by omega)

/-- Separating primes for the first eight classical rotation indices. -/
def gainWitness8 (i : ℕ) : ℕ :=
  match i with
  | 0 => 2
  | 1 => 5
  | 2 => 17
  | 3 => 13
  | 4 => 257
  | 5 => 41
  | 6 => 241
  | 7 => 29
  | _ => 2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem gainWitness8_certificate :
    ∀ j : Fin 8,
      Nat.Prime (gainWitness8 j.val) ∧
      (gainWitness8 j.val ∣ 4 ^ j.val + 1) ∧
      (¬ gainWitness8 j.val ∣ 4 ^ j.val) ∧
      (∀ i : Fin 8, i.val < j.val →
        (¬ gainWitness8 j.val ∣ 4 ^ i.val + 1) ∧
        (¬ gainWitness8 j.val ∣ 4 ^ i.val)) := by
  decide

/-- Exact gain uniqueness for eight indices, with unbounded multiplicities. -/
theorem gain_unique8 (c d : ℕ → ℕ)
    (heq : gainProduct c 8 = gainProduct d 8) :
    ∀ i < 8, c i = d i := by
  apply gain_unique_of_witnesses gainWitness8 c d 8
  · intro j hj
    exact (gainWitness8_certificate ⟨j, hj⟩).1
  · intro j hj
    have h := gainWitness8_certificate ⟨j, hj⟩
    exact ⟨h.2.1, h.2.2.1⟩
  · intro j hj i hi
    exact (gainWitness8_certificate ⟨j, hj⟩).2.2.2
      ⟨i, by omega⟩ hi
  · exact heq

#print axioms gainProduct_val
#print axioms gain_unique_of_witnesses
#print axioms gainWitness8_certificate
#print axioms gain_unique8

end CordicBound


/-! Finite dictionaries and signed rotation counts. -/

namespace CordicBound

open scoped BigOperators

/-- Number of possible positive counts for c rotations is at most 2^c. -/
lemma count_choices_le (c : ℕ) : c + 1 ≤ 2 ^ c := by
  induction c with
  | zero => norm_num
  | succ c ih =>
    rw [pow_succ]
    omega

/-- A gain label selects its multiplicity profile, then positive counts. -/
abbrev ProfileCode (n L : ℕ) (profile : Fin L → ℕ → ℕ) :=
  Σ g : Fin L, (i : Fin n) → Fin (profile g i.val + 1)

/-- Bound the size of the codebook without assuming an ordering of rotations. -/
theorem profile_card_le (n L m : ℕ) (profile : Fin L → ℕ → ℕ)
    (budget : ∀ g, (∑ i : Fin n, profile g i.val) ≤ m) :
    Fintype.card (ProfileCode n L profile) ≤ L * 2 ^ m := by
  classical
  unfold ProfileCode
  rw [Fintype.card_sigma]
  calc
    (∑ g : Fin L, Fintype.card ((i : Fin n) → Fin (profile g i.val + 1)))
        ≤ ∑ _g : Fin L, (2 ^ m : ℕ) := by
          apply Finset.sum_le_sum
          intro g _
          rw [Fintype.card_pi]
          simp only [Fintype.card_fin]
          calc
            (∏ i : Fin n, (profile g i.val + 1)) ≤
                ∏ i : Fin n, (2 ^ profile g i.val : ℕ) := by
                  apply Finset.prod_le_prod
                  intro i _
                  exact count_choices_le _
            _ = 2 ^ (∑ i : Fin n, profile g i.val) :=
              Finset.prod_pow_eq_pow_sum _ _ _
            _ ≤ 2 ^ m := pow_le_pow_right' (by norm_num) (budget g)
    _ = L * 2 ^ m := by simp

/-- Exact angle of total counts c and positive counts a. -/
noncomputable def countAngle (n : ℕ) (c a : ℕ → ℕ) : ℝ :=
  ∑ i : Fin n, (2 * (a i.val : ℝ) - (c i.val : ℝ)) *
    Real.arctan (1 / (2 : ℝ) ^ i.val)

/-- For a codeword, calculate its angle from the gain profile. -/
noncomputable def profileAngle (n L : ℕ) (profile : Fin L → ℕ → ℕ)
    (w : ProfileCode n L profile) : ℝ :=
  ∑ i : Fin n, (2 * ((w.2 i).val : ℝ) - (profile w.1 i.val : ℝ)) *
    Real.arctan (1 / (2 : ℝ) ^ i.val)

/-- General pigeonhole lemma for a finite set of codes. -/
theorem finite_cover_bound (N : ℕ) {W : Type} [Fintype W]
    (angle : W → ℝ)
    (cover : ∀ x : ℝ, 0 ≤ x → x ≤ 2 * (N : ℝ) →
      ∃ w, |x - angle w| ≤ 1) :
    N ≤ Fintype.card W := by
  classical
  have hcover : ∀ i : Fin N, ∃ w, |grid N i - angle w| ≤ 1 := by
    intro i
    exact cover (grid N i) (grid_mem N i).1 (grid_mem N i).2
  choose f hf using hcover
  have inj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hi := hf i
    have hj := hf j
    rw [← hij] at hj
    have ht : |grid N i - grid N j| ≤ 2 * (1 : ℝ) := by
      calc
        |grid N i - grid N j| =
            |(grid N i - angle (f i)) + (angle (f i) - grid N j)| := by
              congr 1; ring
        _ ≤ |grid N i - angle (f i)| + |angle (f i) - grid N j| :=
              abs_add_le _ _
        _ ≤ 2 * (1 : ℝ) := by
              rw [abs_sub_comm (angle (f i)) (grid N j)]
              linarith
    exact (not_lt_of_ge ht) (grid_separated N i j hne)
  simpa using Fintype.card_le_of_injective f inj

/-- CORDIC bound for the first eight indices, in the count model.
The supplied L profiles represent all squared gains used. Angles are unwrapped.
The cover hypothesis uses scaled coordinates x = 2^p*(theta+1).
All representative profiles have total multiplicity at most m. -/
theorem cordic8_count_bound (p L m : ℕ) (profile : Fin L → ℕ → ℕ)
    (budget : ∀ g, (∑ i : Fin 8, profile g i.val) ≤ m)
    (cover : ∀ x : ℝ, 0 ≤ x → x ≤ 2 * ((2^p : ℕ) : ℝ) →
      ∃ (g : Fin L) (c a : ℕ → ℕ),
        gainProduct c 8 = gainProduct (profile g) 8 ∧
        (∀ i : Fin 8, a i.val ≤ c i.val) ∧
        |x - ((2^p : ℕ) : ℝ) * (countAngle 8 c a + 1)| ≤ 1) :
    2^p ≤ L * 2^m := by
  classical
  have hcover : ∀ x : ℝ, 0 ≤ x → x ≤ 2 * ((2^p : ℕ) : ℝ) →
      ∃ w : ProfileCode 8 L profile,
        |x - ((2^p : ℕ) : ℝ) * (profileAngle 8 L profile w + 1)| ≤ 1 := by
    intro x hx0 hx1
    obtain ⟨g, c, a, hg, ha, herr⟩ := cover x hx0 hx1
    have hc := gain_unique8 c (profile g) hg
    let w : ProfileCode 8 L profile :=
      ⟨g, fun i => ⟨a i.val, by
        have hh := ha i
        rw [← hc i.val i.isLt]
        omega⟩⟩
    have hang : profileAngle 8 L profile w = countAngle 8 c a := by
      unfold profileAngle countAngle
      apply Finset.sum_congr rfl
      intro i _
      change (2 * (a i.val : ℝ) - (profile g i.val : ℝ)) * _ =
        (2 * (a i.val : ℝ) - (c i.val : ℝ)) * _
      rw [hc i.val i.isLt]
    exact ⟨w, by rw [hang]; exact herr⟩
  exact (finite_cover_bound (2^p)
    (fun w : ProfileCode 8 L profile =>
      ((2^p : ℕ) : ℝ) * (profileAngle 8 L profile w + 1)) hcover).trans
      (profile_card_le 8 L m profile budget)

#print axioms count_choices_le
#print axioms profile_card_le
#print axioms finite_cover_bound
#print axioms cordic8_count_bound

end CordicBound


/-! General finite-dictionary bounds and sixteen-index certificates. -/

namespace CordicBound

open scoped BigOperators

/-- Count-model bound at any index limit, assuming exact gain uniqueness. -/
theorem cordic_count_bound_of_unique (n p L m : ℕ) (profile : Fin L → ℕ → ℕ)
    (unique : ∀ c d : ℕ → ℕ, gainProduct c n = gainProduct d n →
      ∀ i < n, c i = d i)
    (budget : ∀ g, (∑ i : Fin n, profile g i.val) ≤ m)
    (cover : ∀ x : ℝ, 0 ≤ x → x ≤ 2 * ((2^p : ℕ) : ℝ) →
      ∃ (g : Fin L) (c a : ℕ → ℕ),
        gainProduct c n = gainProduct (profile g) n ∧
        (∀ i : Fin n, a i.val ≤ c i.val) ∧
        |x - ((2^p : ℕ) : ℝ) * (countAngle n c a + 1)| ≤ 1) :
    2^p ≤ L * 2^m := by
  classical
  have hcover : ∀ x : ℝ, 0 ≤ x → x ≤ 2 * ((2^p : ℕ) : ℝ) →
      ∃ w : ProfileCode n L profile,
        |x - ((2^p : ℕ) : ℝ) * (profileAngle n L profile w + 1)| ≤ 1 := by
    intro x hx0 hx1
    obtain ⟨g, c, a, hg, ha, herr⟩ := cover x hx0 hx1
    have hc := unique c (profile g) hg
    let w : ProfileCode n L profile :=
      ⟨g, fun i => ⟨a i.val, by
        have hh := ha i
        rw [← hc i.val i.isLt]
        omega⟩⟩
    have hang : profileAngle n L profile w = countAngle n c a := by
      unfold profileAngle countAngle
      apply Finset.sum_congr rfl
      intro i _
      change (2 * (a i.val : ℝ) - (profile g i.val : ℝ)) * _ =
        (2 * (a i.val : ℝ) - (c i.val : ℝ)) * _
      rw [hc i.val i.isLt]
    exact ⟨w, by rw [hang]; exact herr⟩
  exact (finite_cover_bound (2^p)
    (fun w : ProfileCode n L profile =>
      ((2^p : ℕ) : ℝ) * (profileAngle n L profile w + 1)) hcover).trans
      (profile_card_le n L m profile budget)

/-- General count-model bound. The only additional number-theoretic
hypothesis is existence of separating prime witnesses up to n. -/
theorem cordic_count_bound_of_witnesses (n p L m : ℕ)
    (prime : ℕ → ℕ) (profile : Fin L → ℕ → ℕ)
    (hp : ∀ j < n, Nat.Prime (prime j))
    (hdiag : ∀ j < n, (prime j ∣ 4 ^ j + 1) ∧ ¬ prime j ∣ 4 ^ j)
    (hzero : ∀ j < n, ∀ i < j,
      (¬ prime j ∣ 4 ^ i + 1) ∧ ¬ prime j ∣ 4 ^ i)
    (budget : ∀ g, (∑ i : Fin n, profile g i.val) ≤ m)
    (cover : ∀ x : ℝ, 0 ≤ x → x ≤ 2 * ((2^p : ℕ) : ℝ) →
      ∃ (g : Fin L) (c a : ℕ → ℕ),
        gainProduct c n = gainProduct (profile g) n ∧
        (∀ i : Fin n, a i.val ≤ c i.val) ∧
        |x - ((2^p : ℕ) : ℝ) * (countAngle n c a + 1)| ≤ 1) :
    2^p ≤ L * 2^m := by
  apply cordic_count_bound_of_unique n p L m profile _ budget cover
  intro c d heq
  exact gain_unique_of_witnesses prime c d n hp hdiag hzero heq

/-- Explicit separating primes for the first sixteen indices. -/
def gainWitness16 (i : ℕ) : ℕ :=
  match i with
  | 0 => 2
  | 1 => 5
  | 2 => 17
  | 3 => 13
  | 4 => 257
  | 5 => 41
  | 6 => 241
  | 7 => 29
  | 8 => 65537
  | 9 => 37
  | 10 => 61681
  | 11 => 397
  | 12 => 97
  | 13 => 53
  | 14 => 15790321
  | 15 => 61
  | _ => 2

/- Each listed prime is certified separately to avoid a large reduction. -/
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem gainWitness16_prime (j : Fin 16) :
    Nat.Prime (gainWitness16 j.val) := by
  fin_cases j <;> norm_num [gainWitness16]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem gainWitness16_certificate :
    ∀ j : Fin 16,
      Nat.Prime (gainWitness16 j.val) ∧
      (gainWitness16 j.val ∣ 4 ^ j.val + 1) ∧
      (¬ gainWitness16 j.val ∣ 4 ^ j.val) ∧
      (∀ i : Fin 16, i.val < j.val →
        (¬ gainWitness16 j.val ∣ 4 ^ i.val + 1) ∧
        (¬ gainWitness16 j.val ∣ 4 ^ i.val)) := by
  intro j
  refine ⟨gainWitness16_prime j, ?_, ?_, ?_⟩
  · fin_cases j <;> norm_num [gainWitness16]
  · fin_cases j <;> norm_num [gainWitness16]
  · intro i hi
    fin_cases j <;> fin_cases i <;> norm_num [gainWitness16] at *

/-- Unbounded multiplicities, restricted to sixteen indices. -/
theorem gain_unique16 (c d : ℕ → ℕ)
    (heq : gainProduct c 16 = gainProduct d 16) :
    ∀ i < 16, c i = d i := by
  apply gain_unique_of_witnesses gainWitness16 c d 16
  · intro j hj
    exact (gainWitness16_certificate ⟨j, hj⟩).1
  · intro j hj
    have h := gainWitness16_certificate ⟨j, hj⟩
    exact ⟨h.2.1, h.2.2.1⟩
  · intro j hj i hi
    exact (gainWitness16_certificate ⟨j, hj⟩).2.2.2
      ⟨i, by omega⟩ hi
  · exact heq

/-- Unconditional count-model theorem for sixteen indices. -/
theorem cordic16_count_bound (p L m : ℕ) (profile : Fin L → ℕ → ℕ)
    (budget : ∀ g, (∑ i : Fin 16, profile g i.val) ≤ m)
    (cover : ∀ x : ℝ, 0 ≤ x → x ≤ 2 * ((2^p : ℕ) : ℝ) →
      ∃ (g : Fin L) (c a : ℕ → ℕ),
        gainProduct c 16 = gainProduct (profile g) 16 ∧
        (∀ i : Fin 16, a i.val ≤ c i.val) ∧
        |x - ((2^p : ℕ) : ℝ) * (countAngle 16 c a + 1)| ≤ 1) :
    2^p ≤ L * 2^m := by
  exact cordic_count_bound_of_unique 16 p L m profile gain_unique16 budget cover

#print axioms cordic_count_bound_of_unique
#print axioms cordic_count_bound_of_witnesses
#print axioms gainWitness16_prime
#print axioms gainWitness16_certificate
#print axioms gain_unique16
#print axioms cordic16_count_bound

end CordicBound

/-! Reduction from primitive divisors to separating prime witnesses. -/
namespace CordicBound
open scoped BigOperators

/-- The required special case of the classical primitive divisor theorem.
This is a proposition, not an axiom or a claimed Lean theorem. -/
def PrimitiveFour : Prop :=
  ∀ j : ℕ, 0 < j → ∃ q : ℕ, Nat.Prime q ∧
    q ∣ 2 ^ (4 * j) - 1 ∧
    (∀ k : ℕ, 0 < k → k < 4 * j → ¬ q ∣ 2 ^ k - 1)

lemma four_square_difference (j : ℕ) :
    (2 : ℕ) ^ (4 * j) - 1 = (4 ^ j + 1) * (4 ^ j - 1) := by
  have hpow : (2 : ℕ) ^ (4 * j) = (4 ^ j) ^ 2 := by
    calc
      (2 : ℕ) ^ (4 * j) = (2 ^ (2 * j)) ^ 2 := by
        rw [← pow_mul, show 2 * j * 2 = 4 * j by omega]
      _ = (4 ^ j) ^ 2 := by
        simp only [pow_mul, show (2 : ℕ) ^ 2 = 4 by decide]
  rw [hpow]
  simpa only [one_pow] using Nat.pow_two_sub_pow_two (4 ^ j) 1

/-- A primitive prime of 2^(4*j)-1 separates the j-th CORDIC gain. -/
theorem primitiveFour_to_witness (bz : PrimitiveFour) (j : ℕ) :
    ∃ q : ℕ, Nat.Prime q ∧
      (q ∣ 4 ^ j + 1 ∧ ¬ q ∣ 4 ^ j) ∧
      (∀ i < j, (¬ q ∣ 4 ^ i + 1) ∧ ¬ q ∣ 4 ^ i) := by
  by_cases hj : j = 0
  · subst j
    refine ⟨2, Nat.prime_two, ?_, ?_⟩
    · norm_num
    · intro i hi
      omega
  · obtain ⟨q, hp, hd, hprim⟩ := bz j (by omega)
    have hn2 : ¬ q ∣ 2 := by
      intro h
      have hpow : q ∣ (2 : ℕ) ^ (4 * j) :=
        h.trans (dvd_pow_self 2 (by omega))
      have hs := Nat.dvd_sub hpow hd
      have hpos : 0 < (2 : ℕ) ^ (4 * j) := by positivity
      have he : (2 : ℕ) ^ (4 * j) - (2 ^ (4 * j) - 1) = 1 := by omega
      rw [he] at hs
      exact hp.ne_one (Nat.eq_one_of_dvd_one hs)
    have hden (i : ℕ) : ¬ q ∣ 4 ^ i := by
      intro h
      have h4 := hp.dvd_of_dvd_pow h
      have hsq : q ∣ (2 : ℕ) ^ 2 := by simpa using h4
      exact hn2 (hp.dvd_of_dvd_pow hsq)
    have hminus : ¬ q ∣ 4 ^ j - 1 := by
      intro h
      apply hprim (2 * j) (by omega) (by omega)
      simpa only [pow_mul, show (2 : ℕ) ^ 2 = 4 by decide] using h
    have hprod : q ∣ (4 ^ j + 1) * (4 ^ j - 1) := by
      rw [← four_square_difference]
      exact hd
    have hplus : q ∣ 4 ^ j + 1 := by
      rcases hp.dvd_mul.mp hprod with h | h
      · exact h
      · exact (hminus h).elim
    refine ⟨q, hp, ⟨hplus, hden j⟩, ?_⟩
    intro i hi
    refine ⟨?_, hden i⟩
    intro h
    by_cases hi0 : i = 0
    · subst i
      exact hn2 (by simpa using h)
    · apply hprim (4 * i) (by omega) (by omega)
      rw [four_square_difference]
      exact Nat.dvd_mul_right_of_dvd h _

/-- The general gain uniqueness result conditional only on PrimitiveFour. -/
theorem gain_unique_of_primitiveFour (bz : PrimitiveFour)
    (n : ℕ) (c d : ℕ → ℕ)
    (heq : gainProduct c n = gainProduct d n) :
    ∀ i < n, c i = d i := by
  classical
  choose prime hw using (primitiveFour_to_witness bz)
  apply gain_unique_of_witnesses prime c d n
  · intro j _
    exact (hw j).1
  · intro j _
    exact (hw j).2.1
  · intro j _ i hi
    exact (hw j).2.2 i hi
  · exact heq

/-- Full count-model theorem for arbitrary finite index ranges, conditional
only on the stated special case of Bang–Zsigmondy. -/
theorem cordic_count_bound_of_primitiveFour (bz : PrimitiveFour)
    (n p L m : ℕ) (profile : Fin L → ℕ → ℕ)
    (budget : ∀ g, (∑ i : Fin n, profile g i.val) ≤ m)
    (cover : ∀ x : ℝ, 0 ≤ x → x ≤ 2 * ((2^p : ℕ) : ℝ) →
      ∃ (g : Fin L) (c a : ℕ → ℕ),
        gainProduct c n = gainProduct (profile g) n ∧
        (∀ i : Fin n, a i.val ≤ c i.val) ∧
        |x - ((2^p : ℕ) : ℝ) * (countAngle n c a + 1)| ≤ 1) :
    2^p ≤ L * 2^m := by
  exact cordic_count_bound_of_unique n p L m profile
    (gain_unique_of_primitiveFour bz n) budget cover

#print axioms primitiveFour_to_witness
#print axioms gain_unique_of_primitiveFour
#print axioms cordic_count_bound_of_primitiveFour
end CordicBound

/-! Quantitative separation of rational squared gains. -/
namespace CordicBound

/-- Exponent of the common power-of-four denominator before cancellation. -/
def gainWeight (c : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => gainWeight c n + n * c n

/-- Numerator before cancellation. -/
def gainNumerator (c : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => gainNumerator c n * (4 ^ n + 1) ^ c n

lemma gainProduct_scaled (c : ℕ → ℕ) (n : ℕ) :
    gainProduct c n * (4 : ℚ) ^ gainWeight c n =
      (gainNumerator c n : ℚ) := by
  induction n with
  | zero => simp [gainProduct, gainWeight, gainNumerator]
  | succ n ih =>
    have hstep : gainSq n ^ c n * (4 : ℚ) ^ (n * c n) =
        ((4 : ℚ) ^ n + 1) ^ c n := by
      unfold gainSq
      push_cast
      rw [div_pow, pow_mul]
      field_simp
    calc
      gainProduct c (n + 1) * (4 : ℚ) ^ gainWeight c (n + 1) =
          (gainProduct c n * (4 : ℚ) ^ gainWeight c n) *
          (gainSq n ^ c n * (4 : ℚ) ^ (n * c n)) := by
            simp only [gainProduct, gainWeight, pow_add]
            ring
      _ = (gainNumerator c (n + 1) : ℚ) := by
            rw [ih, hstep]
            simp only [gainNumerator, Nat.cast_mul, Nat.cast_pow, Nat.cast_add,
              Nat.cast_ofNat, Nat.cast_one]

/-- Every gain with weight at most W lies on a common rational lattice. -/
theorem gain_lattice (c : ℕ → ℕ) (n W : ℕ)
    (hw : gainWeight c n ≤ W) :
    ∃ a : ℕ, gainProduct c n * (4 : ℚ) ^ W = (a : ℚ) := by
  refine ⟨gainNumerator c n * 4 ^ (W - gainWeight c n), ?_⟩
  have h : W = gainWeight c n + (W - gainWeight c n) := by omega
  calc
    gainProduct c n * (4 : ℚ) ^ W =
        (gainProduct c n * (4 : ℚ) ^ gainWeight c n) *
          (4 : ℚ) ^ (W - gainWeight c n) := by
            calc
              gainProduct c n * (4 : ℚ) ^ W =
                  gainProduct c n * (4 : ℚ) ^
                    (gainWeight c n + (W - gainWeight c n)) := by
                      exact congrArg (fun k : ℕ => gainProduct c n * (4 : ℚ) ^ k) h
              _ = _ := by rw [pow_add]; ring
    _ = _ := by
      rw [gainProduct_scaled]
      push_cast
      rfl

/-- Distinct rational squared gains are separated by at least 4^(-W).
This quantitative statement does not assume Bang–Zsigmondy. -/
theorem gain_separation (c d : ℕ → ℕ) (n W : ℕ)
    (hc : gainWeight c n ≤ W) (hd : gainWeight d n ≤ W)
    (hne : gainProduct c n ≠ gainProduct d n) :
    1 ≤ |gainProduct c n - gainProduct d n| * (4 : ℚ) ^ W := by
  obtain ⟨a, ha⟩ := gain_lattice c n W hc
  obtain ⟨b, hb⟩ := gain_lattice d n W hd
  have hpos : 0 < (4 : ℚ) ^ W := by positivity
  have hab : a ≠ b := by
    intro h
    have he : gainProduct c n * (4 : ℚ) ^ W =
        gainProduct d n * (4 : ℚ) ^ W := by rw [ha, hb, h]
    exact hne (mul_right_cancel₀ (ne_of_gt hpos) he)
  have hint : (1 : ℚ) ≤ |(a : ℚ) - (b : ℚ)| := by
    rcases lt_or_gt_of_ne hab with h | h
    · have h' : (a : ℚ) + 1 ≤ (b : ℚ) := by
        exact_mod_cast (Nat.succ_le_of_lt h)
      rw [abs_of_nonpos (by linarith : (a : ℚ) - (b : ℚ) ≤ 0)]
      linarith
    · have h' : (b : ℚ) + 1 ≤ (a : ℚ) := by
        exact_mod_cast (Nat.succ_le_of_lt h)
      rw [abs_of_nonneg (by linarith : 0 ≤ (a : ℚ) - (b : ℚ))]
      linarith
  calc
    1 ≤ |(a : ℚ) - (b : ℚ)| := hint
    _ = |gainProduct c n - gainProduct d n| * (4 : ℚ) ^ W := by
      rw [← ha, ← hb, ← sub_mul, abs_mul, abs_of_pos hpos]

/-- If two squared gains are too close to be distinct lattice points,
then the squared gains coincide exactly. -/
theorem gain_close_eq (c d : ℕ → ℕ) (n W : ℕ)
    (hc : gainWeight c n ≤ W) (hd : gainWeight d n ≤ W)
    (hclose : |gainProduct c n - gainProduct d n| * (4 : ℚ) ^ W < 1) :
    gainProduct c n = gainProduct d n := by
  by_contra hne
  exact (not_lt_of_ge (gain_separation c d n W hc hd hne)) hclose

#print axioms gainProduct_scaled
#print axioms gain_lattice
#print axioms gain_separation
#print axioms gain_close_eq

/-- Below the lattice spacing, approximate agreement also determines the
multiplicity profile, conditional on the classical primitive divisor theorem. -/
theorem gain_profile_close_unique (bz : PrimitiveFour)
    (c d : ℕ → ℕ) (n W : ℕ)
    (hc : gainWeight c n ≤ W) (hd : gainWeight d n ≤ W)
    (hclose : |gainProduct c n - gainProduct d n| * (4 : ℚ) ^ W < 1) :
    ∀ i < n, c i = d i := by
  exact gain_unique_of_primitiveFour bz n c d (gain_close_eq c d n W hc hd hclose)

/-- The corresponding unconditional finite-index result. -/
theorem gain_profile_close_unique16 (c d : ℕ → ℕ) (W : ℕ)
    (hc : gainWeight c 16 ≤ W) (hd : gainWeight d 16 ≤ W)
    (hclose : |gainProduct c 16 - gainProduct d 16| * (4 : ℚ) ^ W < 1) :
    ∀ i < 16, c i = d i := by
  exact gain_unique16 c d (gain_close_eq c d 16 W hc hd hclose)

#print axioms gain_profile_close_unique
#print axioms gain_profile_close_unique16
end CordicBound

/-! Approximate gain labels and lattice intervals. -/
namespace CordicBound
open scoped BigOperators

/-- The first nonnegative lattice integer in a bucket, or zero if empty. -/
noncomputable def bucketStart (t r : ℚ) : ℕ := by
  classical
  exact if h : ∃ a : ℕ, |(a : ℚ) - t| ≤ r then Nat.find h else 0

/-- Every lattice integer in a bucket has an offset smaller than K. -/
theorem bucket_offset (t r : ℚ) (K a : ℕ)
    (ha : |(a : ℚ) - t| ≤ r) (hK : 2 * r < (K : ℚ)) :
    ∃ k : Fin K, bucketStart t r + k.val = a := by
  classical
  have hex : ∃ b : ℕ, |(b : ℚ) - t| ≤ r := ⟨a, ha⟩
  have hs : bucketStart t r = Nat.find hex := by
    unfold bucketStart
    rw [dite_eq_left hex]
  have hb : |(bucketStart t r : ℚ) - t| ≤ r := by
    rw [hs]
    exact Nat.find_spec hex
  have hle : bucketStart t r ≤ a := by
    rw [hs]
    exact Nat.find_min' hex ha
  have hdiff : (a : ℚ) - (bucketStart t r : ℚ) ≤ 2 * r := by
    have h1 := (abs_le.mp ha).2
    have h2 := (abs_le.mp hb).1
    linarith
  have hcast : ((a - bucketStart t r : ℕ) : ℚ) < (K : ℚ) := by
    rw [Nat.cast_sub hle]
    exact lt_of_le_of_lt hdiff hK
  have hk : a - bucketStart t r < K := by exact_mod_cast hcast
  refine ⟨⟨a - bucketStart t r, hk⟩, ?_⟩
  change bucketStart t r + (a - bucketStart t r) = a
  exact Nat.add_sub_of_le hle

/-- A representative profile for a specified lattice integer, if one exists. -/
noncomputable def latticeRep (n m W b : ℕ) : ℕ → ℕ := by
  classical
  exact if h : ∃ c : ℕ → ℕ,
      (∑ i : Fin n, c i.val) ≤ m ∧
      gainProduct c n * (4 : ℚ)^W = (b : ℚ)
    then Classical.choose h else fun _ => 0

lemma latticeRep_budget (n m W b : ℕ) :
    (∑ i : Fin n, latticeRep n m W b i.val) ≤ m := by
  classical
  unfold latticeRep
  split
  · rename_i h
    exact (Classical.choose_spec h).1
  · simp

lemma latticeRep_gain (n m W b : ℕ) (c : ℕ → ℕ)
    (hc : (∑ i : Fin n, c i.val) ≤ m)
    (hb : gainProduct c n * (4 : ℚ)^W = (b : ℚ)) :
    gainProduct c n = gainProduct (latticeRep n m W b) n := by
  classical
  have hex : ∃ d : ℕ → ℕ, (∑ i : Fin n, d i.val) ≤ m ∧
      gainProduct d n * (4 : ℚ)^W = (b : ℚ) := ⟨c, hc, hb⟩
  have he : gainProduct (latticeRep n m W b) n * (4 : ℚ)^W = (b : ℚ) := by
    unfold latticeRep
    rw [dite_eq_left hex]
    exact (Classical.choose_spec hex).2
  apply mul_right_cancel₀ (show (4 : ℚ)^W ≠ 0 by positivity)
  exact hb.trans he.symm

/-- The exact count theorem with an arbitrary finite set of gain labels. -/
theorem cordic_count_bound_finite_labels {G : Type} [Fintype G]
    (n p m : ℕ) (profile : G → ℕ → ℕ)
    (unique : ∀ c d : ℕ → ℕ, gainProduct c n = gainProduct d n →
      ∀ i < n, c i = d i)
    (budget : ∀ g, (∑ i : Fin n, profile g i.val) ≤ m)
    (cover : ∀ x : ℝ, 0 ≤ x → x ≤ 2 * ((2^p : ℕ) : ℝ) →
      ∃ (g : G) (c a : ℕ → ℕ),
        gainProduct c n = gainProduct (profile g) n ∧
        (∀ i : Fin n, a i.val ≤ c i.val) ∧
        |x - ((2^p : ℕ) : ℝ) * (countAngle n c a + 1)| ≤ 1) :
    2^p ≤ Fintype.card G * 2^m := by
  classical
  let e := Fintype.equivFin G
  apply cordic_count_bound_of_unique n p (Fintype.card G) m
    (fun g => profile (e.symm g)) unique
  · intro g
    exact budget (e.symm g)
  · intro x hx0 hx1
    obtain ⟨g, c, a, hg, ha, herr⟩ := cover x hx0 hx1
    exact ⟨e g, c, a, by simpa using hg, ha, herr⟩

/-- Approximate squared-gain trade-off. K is any natural number strictly
larger than 2*delta*4^W. Exact gain uniqueness is explicit. -/
theorem cordic_approx_bound_of_unique (n p L m W K : ℕ)
    (center : Fin L → ℚ) (delta : ℚ)
    (unique : ∀ c d : ℕ → ℕ, gainProduct c n = gainProduct d n →
      ∀ i < n, c i = d i)
    (hK : 2 * delta * (4 : ℚ)^W < (K : ℚ))
    (cover : ∀ x : ℝ, 0 ≤ x → x ≤ 2 * ((2^p : ℕ) : ℝ) →
      ∃ (g : Fin L) (c a : ℕ → ℕ),
        (∑ i : Fin n, c i.val) ≤ m ∧ gainWeight c n ≤ W ∧
        |gainProduct c n - center g| ≤ delta ∧
        (∀ i : Fin n, a i.val ≤ c i.val) ∧
        |x - ((2^p : ℕ) : ℝ) * (countAngle n c a + 1)| ≤ 1) :
    2^p ≤ L * K * 2^m := by
  classical
  let D : ℚ := 4^W
  have hD : 0 < D := by dsimp [D]; positivity
  let start : Fin L → ℕ := fun g => bucketStart (center g * D) (delta * D)
  let profile : Fin L × Fin K → ℕ → ℕ := fun w =>
    latticeRep n m W (start w.1 + w.2.val)
  have hbudget : ∀ w, (∑ i : Fin n, profile w i.val) ≤ m := by
    intro w
    exact latticeRep_budget n m W (start w.1 + w.2.val)
  have hc : ∀ x : ℝ, 0 ≤ x → x ≤ 2 * ((2^p : ℕ) : ℝ) →
      ∃ (w : Fin L × Fin K) (c a : ℕ → ℕ),
        gainProduct c n = gainProduct (profile w) n ∧
        (∀ i : Fin n, a i.val ≤ c i.val) ∧
        |x - ((2^p : ℕ) : ℝ) * (countAngle n c a + 1)| ≤ 1 := by
    intro x hx0 hx1
    obtain ⟨g, c, a, hb, hw, hclose, ha, herr⟩ := cover x hx0 hx1
    obtain ⟨b, hlat⟩ := gain_lattice c n W hw
    have hlat' : gainProduct c n * D = (b : ℚ) := hlat
    have hbclose : |(b : ℚ) - center g * D| ≤ delta * D := by
      rw [← hlat', ← sub_mul, abs_mul, abs_of_pos hD]
      exact mul_le_mul_of_nonneg_right hclose (le_of_lt hD)
    have hK' : 2 * (delta * D) < (K : ℚ) := by
      rw [← mul_assoc]
      exact hK
    obtain ⟨k, hk⟩ := bucket_offset (center g * D) (delta * D) K b hbclose hK'
    have he : start g + k.val = b := hk
    refine ⟨(g, k), c, a, ?_, ha, herr⟩
    change gainProduct c n = gainProduct (latticeRep n m W (start g + k.val)) n
    rw [he]
    exact latticeRep_gain n m W b c hb hlat
  simpa [Fintype.card_prod] using
    (cordic_count_bound_finite_labels n p m profile unique hbudget hc)

/-- Unconditional approximate trade-off for the first sixteen indices. -/
theorem cordic16_approx_bound (p L m W K : ℕ)
    (center : Fin L → ℚ) (delta : ℚ)
    (hK : 2 * delta * (4 : ℚ)^W < (K : ℚ))
    (cover : ∀ x : ℝ, 0 ≤ x → x ≤ 2 * ((2^p : ℕ) : ℝ) →
      ∃ (g : Fin L) (c a : ℕ → ℕ),
        (∑ i : Fin 16, c i.val) ≤ m ∧ gainWeight c 16 ≤ W ∧
        |gainProduct c 16 - center g| ≤ delta ∧
        (∀ i : Fin 16, a i.val ≤ c i.val) ∧
        |x - ((2^p : ℕ) : ℝ) * (countAngle 16 c a + 1)| ≤ 1) :
    2^p ≤ L * K * 2^m := by
  exact cordic_approx_bound_of_unique 16 p L m W K center delta gain_unique16 hK cover

/-- General approximate trade-off conditional on the primitive-divisor theorem. -/
theorem cordic_approx_bound_of_primitiveFour (bz : PrimitiveFour)
    (n p L m W K : ℕ) (center : Fin L → ℚ) (delta : ℚ)
    (hK : 2 * delta * (4 : ℚ)^W < (K : ℚ))
    (cover : ∀ x : ℝ, 0 ≤ x → x ≤ 2 * ((2^p : ℕ) : ℝ) →
      ∃ (g : Fin L) (c a : ℕ → ℕ),
        (∑ i : Fin n, c i.val) ≤ m ∧ gainWeight c n ≤ W ∧
        |gainProduct c n - center g| ≤ delta ∧
        (∀ i : Fin n, a i.val ≤ c i.val) ∧
        |x - ((2^p : ℕ) : ℝ) * (countAngle n c a + 1)| ≤ 1) :
    2^p ≤ L * K * 2^m := by
  exact cordic_approx_bound_of_unique n p L m W K center delta
    (gain_unique_of_primitiveFour bz n) hK cover

#print axioms bucket_offset
#print axioms latticeRep_budget
#print axioms latticeRep_gain
#print axioms cordic_count_bound_finite_labels
#print axioms cordic_approx_bound_of_unique
#print axioms cordic16_approx_bound
#print axioms cordic_approx_bound_of_primitiveFour
end CordicBound

/-! Weighted bucket capacity and modulo-three weights. -/
namespace CordicBound
open scoped BigOperators

/-- A code consists of a gain label, a profile in its bucket, and positive
rotation counts. No assumption of exact gain uniqueness is necessary. -/
abbrev WeightedCode {G : Type} {P : G → Type} (n : ℕ)
    (profile : (g : G) → P g → ℕ → ℕ) :=
  Σ g : G, Σ h : P g, (i : Fin n) → Fin (profile g h i.val + 1)

/-- Exact cardinality of a weighted codebook. -/
theorem weighted_code_card {G : Type} [Fintype G] {P : G → Type}
    [∀ g, Fintype (P g)] (n : ℕ)
    (profile : (g : G) → P g → ℕ → ℕ) :
    Fintype.card (WeightedCode n profile) =
      ∑ g : G, ∑ h : P g, ∏ i : Fin n, (profile g h i.val + 1) := by
  classical
  simp only [WeightedCode, Fintype.card_sigma, Fintype.card_pi, Fintype.card_fin]

/-- The weighted capacity bound for any finite family of gain buckets.
The bucket family is supplied explicitly; in the paper it consists of all
profiles satisfying the rotation budget and gain tolerance. -/
theorem weighted_cover_bound {G : Type} [Fintype G] {P : G → Type}
    [∀ g, Fintype (P g)] (n p B : ℕ)
    (profile : (g : G) → P g → ℕ → ℕ)
    (capacity : ∀ g : G,
      (∑ h : P g, ∏ i : Fin n, (profile g h i.val + 1)) ≤ B)
    (cover : ∀ x : ℝ, 0 ≤ x → x ≤ 2 * ((2^p : ℕ) : ℝ) →
      ∃ (g : G) (h : P g) (a : ℕ → ℕ),
        (∀ i : Fin n, a i.val ≤ profile g h i.val) ∧
        |x - ((2^p : ℕ) : ℝ) * (countAngle n (profile g h) a + 1)| ≤ 1) :
    2^p ≤ Fintype.card G * B := by
  classical
  let angle : WeightedCode n profile → ℝ := fun w =>
    ((2^p : ℕ) : ℝ) *
      ((∑ i : Fin n, (2 * ((w.2.2 i).val : ℝ) -
        (profile w.1 w.2.1 i.val : ℝ)) * Real.arctan (1 / (2 : ℝ)^i.val)) + 1)
  have hc : ∀ x : ℝ, 0 ≤ x → x ≤ 2 * ((2^p : ℕ) : ℝ) →
      ∃ w, |x - angle w| ≤ 1 := by
    intro x hx0 hx1
    obtain ⟨g, h, a, ha, herr⟩ := cover x hx0 hx1
    let w : WeightedCode n profile :=
      ⟨g, h, fun i => ⟨a i.val, Nat.lt_succ_of_le (ha i)⟩⟩
    exact ⟨w, herr⟩
  calc
    2^p ≤ Fintype.card (WeightedCode n profile) :=
      finite_cover_bound (2^p) angle hc
    _ = ∑ g : G, ∑ h : P g, ∏ i : Fin n, (profile g h i.val + 1) :=
      weighted_code_card n profile
    _ ≤ ∑ _g : G, B := by
      apply Finset.sum_le_sum
      intro g _
      exact capacity g
    _ = Fintype.card G * B := by simp

/-- Multiplicity c = 3h+r costs only 2h+r binary choices in the bound.
This holds even without the additional condition r < 3. -/
theorem residue3_weight_le (h r : ℕ) : 3*h+r+1 ≤ 2^(2*h+r) := by
  induction h with
  | zero => simpa using count_choices_le r
  | succ h ih =>
    calc
      3*(h+1)+r+1 ≤ 4*(3*h+r+1) := by omega
      _ ≤ 4 * 2^(2*h+r) := Nat.mul_le_mul_left 4 ih
      _ = 2^(2*(h+1)+r) := by
        rw [show 2*(h+1)+r = (2*h+r)+2 by omega, pow_add]
        ring

#print axioms weighted_code_card
#print axioms weighted_cover_bound
#print axioms residue3_weight_le
end CordicBound

/-! Logarithmic separation within a modulo-three quotient class. -/
namespace CordicBound

noncomputable def quarterWeight (i : ℕ) : ℝ := (1 / 4 : ℝ)^i

lemma quarterWeight_succ (i : ℕ) :
    quarterWeight (i+1) = quarterWeight i / 4 := by
  simp only [quarterWeight, pow_succ]
  ring

lemma quarterWeight_pos (i : ℕ) : 0 < quarterWeight i := by
  unfold quarterWeight
  positivity

lemma quarterWeight_le_one (i : ℕ) : quarterWeight i ≤ 1 := by
  induction i with
  | zero => simp [quarterWeight]
  | succ i ih =>
    rw [quarterWeight_succ]
    linarith

lemma residue_log_bounds (i : ℕ) :
    (2 / 3 : ℝ) * quarterWeight i ≤ Real.log (1 + quarterWeight i) ∧
    Real.log (1 + quarterWeight i) ≤ quarterWeight i := by
  have hx := quarterWeight_pos i
  have h1 := quarterWeight_le_one i
  constructor
  · apply le_trans _ (Real.le_log_one_add_of_nonneg (le_of_lt hx))
    apply (le_div_iff₀ (by linarith : 0 < quarterWeight i + 2)).2
    nlinarith [mul_nonneg (le_of_lt hx) (sub_nonneg.mpr h1)]
  · have h := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + quarterWeight i)
    linarith

/-- Real-valued version of the rational squared gain product. -/
noncomputable def realGain (c : ℕ → ℕ) : ℕ → ℝ
  | 0 => 1
  | n+1 => realGain c n * (1 + quarterWeight n)^c n

lemma gainSq_real (i : ℕ) : (gainSq i : ℝ) = 1 + quarterWeight i := by
  unfold gainSq quarterWeight
  push_cast
  have h : (4 : ℝ)^i ≠ 0 := by positivity
  rw [add_div, div_self h, div_pow, one_pow]

lemma realGain_eq (c : ℕ → ℕ) (n : ℕ) :
    realGain c n = (gainProduct c n : ℝ) := by
  induction n with
  | zero => simp [realGain, gainProduct]
  | succ n ih =>
    simp only [realGain, gainProduct, Rat.cast_mul, Rat.cast_pow, ih, gainSq_real]

lemma realGain_ge_one (c : ℕ → ℕ) (n : ℕ) : 1 ≤ realGain c n := by
  induction n with
  | zero => simp [realGain]
  | succ n ih =>
    have hb : (1 : ℝ) ≤ 1 + quarterWeight n := by
      linarith [quarterWeight_pos n]
    have hp : (1 : ℝ) ≤ (1 + quarterWeight n)^c n := one_le_pow₀ hb
    calc
      1 = (1 : ℝ) * 1 := by norm_num
      _ ≤ realGain c n * (1 + quarterWeight n)^c n :=
        mul_le_mul ih hp (by norm_num) (by linarith)
      _ = realGain c (n+1) := rfl

lemma realGain_congr (c d : ℕ → ℕ) (n : ℕ)
    (h : ∀ i < n, c i = d i) : realGain c n = realGain d n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hp : ∀ i < n, c i = d i := fun i hi => h i (by omega)
    simp only [realGain, ih hp, h n (by omega)]

lemma realGain_log_step (c : ℕ → ℕ) (n : ℕ) :
    Real.log (realGain c (n+1)) = Real.log (realGain c n) +
      (c n : ℝ) * Real.log (1 + quarterWeight n) := by
  have h1 : realGain c n ≠ 0 := by linarith [realGain_ge_one c n]
  have hb : 0 < 1 + quarterWeight n := by linarith [quarterWeight_pos n]
  have h2 : (1 + quarterWeight n)^c n ≠ 0 := pow_ne_zero _ (ne_of_gt hb)
  rw [realGain, Real.log_mul h1 h2, Real.log_pow]

lemma residue_coeff_le (a b : ℕ) (h : a / 3 = b / 3) :
    |(a : ℝ) - (b : ℝ)| ≤ 2 := by
  have h1 : a ≤ b + 2 := by omega
  have h2 : b ≤ a + 2 := by omega
  have h1' : (a : ℝ) ≤ (b : ℝ) + 2 := by exact_mod_cast h1
  have h2' : (b : ℝ) ≤ (a : ℝ) + 2 := by exact_mod_cast h2
  apply abs_le.mpr
  constructor <;> linarith

lemma residue_coeff_ge (a b : ℕ) (h : a ≠ b) :
    1 ≤ |(a : ℝ) - (b : ℝ)| := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have hh : (a : ℝ) + 1 ≤ (b : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt hlt)
    rw [abs_of_nonpos (by linarith : (a : ℝ) - (b : ℝ) ≤ 0)]
    linarith
  · have hh : (b : ℝ) + 1 ≤ (a : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt hgt)
    rw [abs_of_nonneg (by linarith : 0 ≤ (a : ℝ) - (b : ℝ))]
    linarith

/-- Logarithmic separation, by induction on the length of the profiles. -/
theorem residue_log_separation (c d : ℕ → ℕ) (n : ℕ)
    (hq : ∀ i < n, c i / 3 = d i / 3)
    (hne : ∃ i < n, c i ≠ d i) :
    (8 / 3 : ℝ) * quarterWeight n ≤
      |Real.log (realGain c n) - Real.log (realGain d n)| := by
  induction n with
  | zero => obtain ⟨i, hi, _⟩ := hne; omega
  | succ n ih =>
    have hq' : ∀ i < n, c i / 3 = d i / 3 := fun i hi => hq i (by omega)
    let A := Real.log (realGain c n) - Real.log (realGain d n)
    let B := ((c n : ℝ) - (d n : ℝ)) * Real.log (1 + quarterWeight n)
    have he : Real.log (realGain c (n+1)) - Real.log (realGain d (n+1)) = A + B := by
      rw [realGain_log_step, realGain_log_step]
      dsimp [A, B]
      ring
    rw [he, quarterWeight_succ]
    have hlog := residue_log_bounds n
    have hlog0 : 0 ≤ Real.log (1 + quarterWeight n) := by
      linarith [quarterWeight_pos n, hlog.1]
    have hB : |B| ≤ 2 * quarterWeight n := by
      dsimp [B]
      rw [abs_mul, abs_of_nonneg hlog0]
      exact mul_le_mul (residue_coeff_le (c n) (d n) (hq n (by omega)))
        hlog.2 hlog0 (by norm_num)
    by_cases hprev : ∃ i < n, c i ≠ d i
    · have hA : (8 / 3 : ℝ) * quarterWeight n ≤ |A| := ih hq' hprev
      have htriangle : |A| ≤ |A+B| + |B| := by
        calc
          |A| = |(A+B) + (-B)| := by congr 1; ring
          _ ≤ |A+B| + |-B| := abs_add_le _ _
          _ = |A+B| + |B| := by rw [abs_neg]
      linarith
    · have hsame : ∀ i < n, c i = d i := by
        intro i hi
        by_contra h
        exact hprev ⟨i, hi, h⟩
      have hA : A = 0 := by
        dsimp [A]
        rw [realGain_congr c d n hsame, sub_self]
      obtain ⟨i, hi, hdiff⟩ := hne
      have hin : i = n := by
        by_contra hh
        exact hprev ⟨i, by omega, hdiff⟩
      have hd : c n ≠ d n := by simpa [hin] using hdiff
      have hBlower : (2 / 3 : ℝ) * quarterWeight n ≤ |B| := by
        dsimp [B]
        rw [abs_mul, abs_of_nonneg hlog0]
        calc
          (2 / 3 : ℝ) * quarterWeight n ≤ Real.log (1 + quarterWeight n) := hlog.1
          _ = 1 * Real.log (1 + quarterWeight n) := by rw [one_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_right (residue_coeff_ge (c n) (d n) hd) hlog0
      rw [hA, zero_add]
      linarith

/-- On [1,∞), logarithmic distance is no larger than ordinary distance. -/
lemma log_dist_le_of_one_le (x y : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    |Real.log x - Real.log y| ≤ |x-y| := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  by_cases h : y ≤ x
  · have hl : Real.log y ≤ Real.log x := Real.log_le_log hy0 h
    rw [abs_of_nonneg (sub_nonneg.mpr hl), abs_of_nonneg (sub_nonneg.mpr h)]
    have hdiv := Real.log_le_sub_one_of_pos (div_pos hx0 hy0)
    rw [Real.log_div (ne_of_gt hx0) (ne_of_gt hy0)] at hdiv
    have hb : x / y - 1 ≤ x-y := by
      have hh : x / y ≤ x-y+1 := by
        apply (div_le_iff₀ hy0).2
        nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hy)]
      linarith
    linarith
  · have h' : x ≤ y := le_of_lt (lt_of_not_ge h)
    have hl : Real.log x ≤ Real.log y := Real.log_le_log hx0 h'
    rw [abs_of_nonpos (sub_nonpos.mpr hl), abs_of_nonpos (sub_nonpos.mpr h')]
    have hdiv := Real.log_le_sub_one_of_pos (div_pos hy0 hx0)
    rw [Real.log_div (ne_of_gt hy0) (ne_of_gt hx0)] at hdiv
    have hb : y / x - 1 ≤ y-x := by
      have hh : y / x ≤ y-x+1 := by
        apply (div_le_iff₀ hx0).2
        nlinarith [mul_nonneg (sub_nonneg.mpr h') (sub_nonneg.mpr hx)]
      linarith
    linarith

/-- Separation for the actual squared CORDIC gains, for any number of indices.
The factor (8/3)*4^(-n) equals (2/3)*4^(-(n-1)) when n is positive. -/
theorem residue_gain_separation (c d : ℕ → ℕ) (n : ℕ)
    (hq : ∀ i < n, c i / 3 = d i / 3)
    (hne : ∃ i < n, c i ≠ d i) :
    (8 / 3 : ℝ) * quarterWeight n ≤
      |(gainProduct c n : ℝ) - (gainProduct d n : ℝ)| := by
  rw [← realGain_eq c n, ← realGain_eq d n]
  exact le_trans (residue_log_separation c d n hq hne)
    (log_dist_le_of_one_le _ _ (realGain_ge_one c n) (realGain_ge_one d n))

#print axioms residue_log_bounds
#print axioms residue_log_separation
#print axioms residue_gain_separation
end CordicBound

/-! Closed residue-class capacity bound. -/
namespace CordicBound
open scoped BigOperators

/-- Normalize a gain bucket to an interval of length strictly less than K. -/
noncomputable def residueCell (x t delta step : ℝ) : ℕ :=
  ⌊(x - (t - delta)) / step⌋₊

lemma residueCell_bounds (x t delta step : ℝ) (K : ℕ)
    (hs : 0 < step) (hK : 2 * delta < (K : ℝ) * step)
    (hx : |x-t| ≤ delta) : residueCell x t delta step < K := by
  have hn : 0 ≤ (x - (t-delta)) / step := by
    apply div_nonneg _ (le_of_lt hs)
    linarith [(abs_le.mp hx).1]
  have hu : (x - (t-delta)) / step < (K : ℝ) := by
    apply (div_lt_iff₀ hs).2
    linarith [(abs_le.mp hx).2]
  unfold residueCell
  exact (Nat.floor_lt hn).2 hu

lemma residueCell_dist (x y t delta step : ℝ) (hs : 0 < step)
    (hx : |x-t| ≤ delta) (hy : |y-t| ≤ delta)
    (he : residueCell x t delta step = residueCell y t delta step) :
    |x-y| < step := by
  let u := (x-(t-delta))/step
  let v := (y-(t-delta))/step
  have hu : 0 ≤ u := by
    dsimp [u]
    apply div_nonneg _ (le_of_lt hs)
    linarith [(abs_le.mp hx).1]
  have hv : 0 ≤ v := by
    dsimp [v]
    apply div_nonneg _ (le_of_lt hs)
    linarith [(abs_le.mp hy).1]
  change ⌊u⌋₊ = ⌊v⌋₊ at he
  have hu1 := Nat.floor_le hu
  have hv1 := Nat.floor_le hv
  have hu2 := Nat.lt_floor_add_one u
  have hv2 := Nat.lt_floor_add_one v
  rw [he] at hu1 hu2
  have hab : |u-v| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hdiff : u-v = (x-y)/step := by
    dsimp [u,v]
    rw [← sub_div]
    congr 1; ring
  rw [hdiff, abs_div, abs_of_pos hs] at hab
  have hh := (div_lt_iff₀ hs).1 hab
  simpa using hh

/-- Per-profile weight bound with the saving given by the quotient sum. -/
theorem residue_profile_weight (n m : ℕ) (c : ℕ → ℕ)
    (budget : (∑ i : Fin n, c i.val) ≤ m) :
    (∏ i : Fin n, (c i.val+1)) ≤
      2^(m - ∑ i : Fin n, c i.val / 3) := by
  have he : ∀ i : Fin n, c i.val + 1 ≤ 2^(c i.val - c i.val / 3) := by
    intro i
    have h := residue3_weight_le (c i.val / 3) (c i.val % 3)
    have h1 : 3*(c i.val/3)+c i.val%3 = c i.val := by omega
    have h2 : 2*(c i.val/3)+c i.val%3 = c i.val-c i.val/3 := by omega
    rw [h2] at h
    omega
  have hs : (∑ i : Fin n, (c i.val - c i.val/3)) +
      (∑ i : Fin n, c i.val/3) = ∑ i : Fin n, c i.val := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    omega
  calc
    (∏ i : Fin n, (c i.val+1)) ≤ ∏ i : Fin n, 2^(c i.val-c i.val/3) := by
      apply Finset.prod_le_prod
      intro i _
      exact he i
    _ = 2^(∑ i : Fin n, (c i.val-c i.val/3)) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ _ := pow_le_pow_right' (by norm_num) (by omega)

/-- The number of quotient profiles of sum s (stars and bars). -/
lemma residue_quotient_card (n s : ℕ) :
    Fintype.card ↥(Finset.piAntidiag (Finset.univ : Finset (Fin n)) s) =
      Nat.choose (n+s-1) s := by
  classical
  rw [Fintype.card_coe, ← Finset.map_sym_eq_piAntidiag, Finset.card_map,
    Finset.sym_univ, Finset.card_univ]
  simpa using (Sym.card_sym_eq_choose (α := Fin n) s)

/-- One profile per quotient class and normalized gain cell, when it exists. -/
noncomputable def residueRep (n m : ℕ) (q : Fin n → ℕ)
    (t delta : ℝ) (k : ℕ) : ℕ → ℕ := by
  classical
  exact if h : ∃ c : ℕ → ℕ,
      (∑ i : Fin n, c i.val) ≤ m ∧
      (∀ i : Fin n, c i.val/3 = q i) ∧
      |(gainProduct c n : ℝ)-t| ≤ delta ∧
      residueCell (gainProduct c n : ℝ) t delta ((8/3 : ℝ)*quarterWeight n) = k
    then Classical.choose h else fun _ => 0

lemma residueRep_weight (n m s : ℕ) (q : Fin n → ℕ)
    (hq : (∑ i, q i) = s) (t delta : ℝ) (k : ℕ) :
    (∏ i : Fin n, (residueRep n m q t delta k i.val+1)) ≤ 2^(m-s) := by
  classical
  unfold residueRep
  split
  · rename_i h
    have hspec := Classical.choose_spec h
    have hsum : (∑ i : Fin n, Classical.choose h i.val / 3) = s := by
      rw [← hq]
      apply Finset.sum_congr rfl
      intro i _
      exact hspec.2.1 i
    simpa [hsum] using residue_profile_weight n m (Classical.choose h) hspec.1
  · simp
    exact Nat.succ_le_of_lt (by positivity)

lemma residueRep_matches (n m : ℕ) (q : Fin n → ℕ)
    (t delta : ℝ) (k : ℕ) (c : ℕ → ℕ)
    (hb : (∑ i : Fin n, c i.val) ≤ m)
    (hq : ∀ i : Fin n, c i.val/3 = q i)
    (hg : |(gainProduct c n : ℝ)-t| ≤ delta)
    (hk : residueCell (gainProduct c n : ℝ) t delta ((8/3 : ℝ)*quarterWeight n) = k) :
    ∀ i < n, c i = residueRep n m q t delta k i := by
  classical
  let step := (8/3 : ℝ)*quarterWeight n
  have hs : 0 < step := by
    dsimp [step]
    exact mul_pos (by norm_num) (quarterWeight_pos n)
  have hex : ∃ d : ℕ → ℕ,
      (∑ i : Fin n, d i.val) ≤ m ∧
      (∀ i : Fin n, d i.val/3 = q i) ∧
      |(gainProduct d n : ℝ)-t| ≤ delta ∧
      residueCell (gainProduct d n : ℝ) t delta step = k := ⟨c,hb,hq,hg,hk⟩
  unfold residueRep
  rw [dite_eq_left hex]
  let d := Classical.choose hex
  have hd := Classical.choose_spec hex
  intro i hi
  by_contra hne
  have hsame : ∀ j < n, c j/3 = d j/3 := by
    intro j hj
    exact (hq ⟨j,hj⟩).trans (hd.2.1 ⟨j,hj⟩).symm
  have hsep := residue_gain_separation c d n hsame ⟨i,hi,hne⟩
  have hclose := residueCell_dist (gainProduct c n : ℝ) (gainProduct d n : ℝ)
    t delta step hs hg hd.2.2.1 (hk.trans hd.2.2.2.symm)
  exact (not_lt_of_ge hsep) hclose

/-- A finite label for the quotient sum, quotient vector, and gain cell. -/
abbrev ResidueLabel (n m K : ℕ) :=
  Σ s : Fin (m/3+1), ↥(Finset.piAntidiag (Finset.univ : Finset (Fin n)) s.val) × Fin K

/-- Closed analytic CORDIC bound; no exact gain uniqueness assumption. -/
theorem cordic_closed_residue_bound (n p L m K : ℕ)
    (center : Fin L → ℝ) (delta : ℝ)
    (hK : 2*delta < (K : ℝ) * ((8/3 : ℝ)*quarterWeight n))
    (cover : ∀ x : ℝ, 0 ≤ x → x ≤ 2*((2^p : ℕ) : ℝ) →
      ∃ (g : Fin L) (c a : ℕ → ℕ),
        (∑ i : Fin n, c i.val) ≤ m ∧
        |(gainProduct c n : ℝ)-center g| ≤ delta ∧
        (∀ i : Fin n, a i.val ≤ c i.val) ∧
        |x - ((2^p : ℕ) : ℝ) * (countAngle n c a + 1)| ≤ 1) :
    2^p ≤ L * (K * ∑ s : Fin (m/3+1), Nat.choose (n+s.val-1) s.val * 2^(m-s.val)) := by
  classical
  let profile : Fin L → ResidueLabel n m K → ℕ → ℕ := fun g w =>
    residueRep n m w.2.1.val (center g) delta w.2.2.val
  have capacity (g : Fin L) :
      (∑ w : ResidueLabel n m K, ∏ i : Fin n, (profile g w i.val+1)) ≤
      K * ∑ s : Fin (m/3+1), Nat.choose (n+s.val-1) s.val * 2^(m-s.val) := by
    calc
      _ ≤ ∑ w : ResidueLabel n m K, 2^(m-w.1.val) := by
        apply Finset.sum_le_sum
        intro w _
        exact residueRep_weight n m w.1.val w.2.1.val
          ((Finset.mem_piAntidiag.mp w.2.1.property).1) (center g) delta w.2.2.val
      _ = _ := by
        simp only [ResidueLabel, Fintype.sum_sigma, Finset.sum_const, nsmul_eq_mul,
          Finset.card_univ, Fintype.card_prod, Fintype.card_fin, residue_quotient_card]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro s _
        simp [Nat.cast_id, mul_assoc, mul_comm]
  have hc : ∀ x : ℝ, 0 ≤ x → x ≤ 2*((2^p : ℕ) : ℝ) →
      ∃ (g : Fin L) (w : ResidueLabel n m K) (a : ℕ → ℕ),
        (∀ i : Fin n, a i.val ≤ profile g w i.val) ∧
        |x - ((2^p : ℕ) : ℝ) * (countAngle n (profile g w) a + 1)| ≤ 1 := by
    intro x hx0 hx1
    obtain ⟨g,c,a,hb,hg,ha,herr⟩ := cover x hx0 hx1
    let q : Fin n → ℕ := fun i => c i.val/3
    let s := ∑ i, q i
    have hsum : 3*s ≤ m := by
      dsimp [s,q]
      rw [Finset.mul_sum]
      apply le_trans _ hb
      apply Finset.sum_le_sum
      intro i _
      omega
    have hsl : s < m/3+1 := by omega
    let sf : Fin (m/3+1) := ⟨s,hsl⟩
    have hqmem : q ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) sf.val := by
      apply Finset.mem_piAntidiag.mpr
      exact ⟨rfl, fun i _ => Finset.mem_univ i⟩
    let step := (8/3 : ℝ)*quarterWeight n
    have hs : 0 < step := by
      dsimp [step]
      exact mul_pos (by norm_num) (quarterWeight_pos n)
    let k := residueCell (gainProduct c n : ℝ) (center g) delta step
    have hkl : k < K := residueCell_bounds _ _ _ _ K hs hK hg
    let w : ResidueLabel n m K := ⟨sf,⟨q,hqmem⟩,⟨k,hkl⟩⟩
    have he : ∀ i < n, c i = profile g w i :=
      residueRep_matches n m q (center g) delta k c hb (fun _ => rfl) hg rfl
    have hang : countAngle n (profile g w) a = countAngle n c a := by
      unfold countAngle
      apply Finset.sum_congr rfl
      intro i _
      rw [← he i.val i.isLt]
    refine ⟨g,w,a,?_,?_⟩
    · intro i
      rw [← he i.val i.isLt]
      exact ha i
    · rw [hang]
      exact herr
  simpa using weighted_cover_bound n p _ profile capacity hc

#print axioms residueCell_bounds
#print axioms residueCell_dist
#print axioms residue_profile_weight
#print axioms residue_quotient_card
#print axioms residueRep_matches
#print axioms cordic_closed_residue_bound

end CordicBound
