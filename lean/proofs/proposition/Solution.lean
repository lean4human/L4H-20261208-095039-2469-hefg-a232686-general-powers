import Target

open PowerSeries

-- Paul D. Hanna posed the conjecture in OEIS A232686, revision 16.
-- TrureTuring's HannaA232686Congruences.result established integrality and the lower moduli.
-- The coordinating Lean4Human agent developed the general factorial coefficient lemmas.

private noncomputable def facCoeff (A : PowerSeries ℚ) (n : ℕ) : ℚ :=
  (n.factorial : ℚ) * coeff n A

private def IntegralAt (A : PowerSeries ℚ) (n : ℕ) : Prop :=
  ∃ z : ℤ, facCoeff A n = (z : ℚ)

private theorem facCoeff_derivative (A : PowerSeries ℚ) (n : ℕ) :
    facCoeff (derivative A) n = facCoeff A (n+1) := by
  unfold facCoeff
  rw [coeff_derivative, Nat.factorial_succ]
  push_cast
  ring

private theorem facCoeff_term (n i j : ℕ) (h : i + j = n) (x y : ℚ) :
    (n.factorial : ℚ) * (x * y) =
      (n.choose i : ℚ) * ((i.factorial : ℚ) * x) * ((j.factorial : ℚ) * y) := by
  have e := Nat.choose_mul_factorial_mul_factorial (show i ≤ n by omega)
  rw [show n - i = j by omega] at e
  rw [← e]
  push_cast
  ring

private theorem facCoeff_mul (A B : PowerSeries ℚ) (n : ℕ) :
    facCoeff (A * B) n = ∑ ij ∈ Finset.antidiagonal n,
      (n.choose ij.1 : ℚ) * facCoeff A ij.1 * facCoeff B ij.2 := by
  unfold facCoeff
  rw [coeff_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ij h => facCoeff_term n ij.1 ij.2
    (Finset.mem_antidiagonal.mp h) _ _

private theorem facCoeff_subst_X_mul (A B : PowerSeries ℚ) (n : ℕ) :
    facCoeff (A.subst (X * B)) n = ∑ j ∈ Finset.range (n+1),
      (n.choose j : ℚ) * facCoeff A j * facCoeff (B^j) (n-j) := by
  have hs : HasSubst (X * B) := HasSubst.of_constantCoeff_zero' (by simp)
  unfold facCoeff
  rw [coeff_subst' hs, finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1))]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j hj
    have h : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    rw [mul_pow, coeff_X_pow_mul', ite_eq_left h, smul_eq_mul]
    exact facCoeff_term n j (n-j) (by omega) _ _
  · intro j hj
    by_contra h
    have hjn : ¬ j ≤ n := by simpa using h
    apply hj
    change coeff j A • coeff n ((X * B) ^ j) = 0
    rw [mul_pow, coeff_X_pow_mul', ite_eq_right hjn, smul_zero]

private noncomputable def bellQ (H : PowerSeries ℚ) (n m : ℕ) : ℚ :=
  facCoeff (H ^ m) n / (m.factorial : ℚ)

private theorem bellQ_succ (H : PowerSeries ℚ) (n m : ℕ) :
    bellQ H (n+1) (m+1) = ∑ ij ∈ Finset.antidiagonal n,
      (n.choose ij.1 : ℚ) * facCoeff H (ij.1+1) * bellQ H ij.2 m := by
  have h : facCoeff (H ^ (m+1)) (n+1) =
      ((m+1 : ℕ) : ℚ) * facCoeff (derivative H * H^m) n := by
    rw [← facCoeff_derivative, derivative_pow, Nat.add_sub_cancel, mul_assoc,
      mul_comm (H^m)]
    unfold facCoeff
    rw [coeff_natCast_mul]
    ring
  unfold bellQ
  rw [h, Nat.factorial_succ, Nat.cast_mul, mul_div_mul_left _ _ (by positivity),
    facCoeff_mul, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ij _
  rw [facCoeff_derivative, div_eq_mul_inv, mul_assoc]

private theorem bellQ_X_mul (F : PowerSeries ℚ) (n m : ℕ) (h : m ≤ n) :
    bellQ (X * F) n m = (n.choose m : ℚ) * facCoeff (F ^ m) (n-m) := by
  unfold bellQ facCoeff
  rw [mul_pow, coeff_X_pow_mul', ite_eq_left h,
    ← Nat.choose_mul_factorial_mul_factorial h]
  push_cast
  have hm : (m.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  apply (div_eq_iff hm).2
  ring

private theorem facCoeff_subst_bell (A F : PowerSeries ℚ) (n : ℕ) :
    facCoeff (A.subst (X * F)) n = ∑ j ∈ Finset.range (n+1),
       facCoeff A j * bellQ (X * F) n j := by
  rw [facCoeff_subst_X_mul]
  apply Finset.sum_congr rfl
  intro j hj
  rw [bellQ_X_mul F n j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
  ring

private theorem facCoeff_X_derivative (A : PowerSeries ℚ) (n : ℕ) :
    facCoeff (X * derivative A) (n+1) = (n+1 : ℕ) * facCoeff A (n+1) := by
  rw [← facCoeff_derivative A n]
  unfold facCoeff
  rw [← pow_one (X : PowerSeries ℚ), coeff_X_pow_mul', ite_eq_left (by omega),
    Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
  ring

private theorem Integral.sum {ι : Type} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, ∃ z : ℤ, f i = (z : ℚ)) :
    ∃ z : ℤ, ∑ i ∈ s, f i = (z : ℚ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨x, hx⟩ := hf i (Finset.mem_insert_self i s)
    obtain ⟨y, hy⟩ := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    exact ⟨x+y, by rw [Finset.sum_insert hi, hx, hy, Int.cast_add]⟩

private theorem Integral.product {A B : PowerSeries ℚ} {n : ℕ}
    (hA : ∀ i ≤ n, IntegralAt A i) (hB : ∀ i ≤ n, IntegralAt B i) :
    IntegralAt (A * B) n := by
  unfold IntegralAt
  rw [facCoeff_mul]
  apply Integral.sum
  intro ij hij
  have h := Finset.mem_antidiagonal.mp hij
  obtain ⟨x, hx⟩ := hA ij.1 (by omega)
  obtain ⟨y, hy⟩ := hB ij.2 (by omega)
  exact ⟨(n.choose ij.1 : ℤ) * x * y, by rw [hx, hy]; push_cast; rfl⟩

private theorem Integral.one (n : ℕ) : IntegralAt 1 n := by
  by_cases h : n = 0
  · exact ⟨1, by simp [facCoeff, h]⟩
  · exact ⟨0, by simp [facCoeff, coeff_one, h]⟩

private theorem Integral.pow {A : PowerSeries ℚ} {n : ℕ} (r : ℕ)
    (hA : ∀ i ≤ n, IntegralAt A i) : IntegralAt (A^r) n := by
  induction r generalizing n with
  | zero => rw [pow_zero]; exact Integral.one n
  | succ r ih =>
    rw [pow_succ]
    exact Integral.product (fun _ hi => ih fun j hj => hA j (hj.trans hi)) hA

private theorem Integral.subst {A B : PowerSeries ℚ} {n : ℕ}
    (hA : ∀ i ≤ n, IntegralAt A i) (hB : ∀ i < n, IntegralAt B i) :
    IntegralAt (A.subst (X * B)) n := by
  unfold IntegralAt
  rw [facCoeff_subst_X_mul]
  apply Integral.sum
  intro i hi
  have h := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  obtain ⟨x, hx⟩ := hA i h
  have hp : IntegralAt (B^i) (n-i) := by
    by_cases he : i = 0
    · rw [he, pow_zero]; exact Integral.one _
    · exact Integral.pow i fun j hj => hB j (by omega)
  obtain ⟨y, hy⟩ := hp
  exact ⟨(n.choose i : ℤ) * x * y, by rw [hx, hy]; push_cast; rfl⟩

private theorem Integral.zero {A : PowerSeries ℚ} (hc : constantCoeff A = 1) :
    IntegralAt A 0 :=
  ⟨1, by simp [facCoeff, coeff_zero_eq_constantCoeff_apply, hc]⟩

private theorem Integral.deriv {A : PowerSeries ℚ} {n : ℕ} (ha : IntegralAt A (n+1)) :
    IntegralAt (derivative A) n := by
  unfold IntegralAt
  rw [facCoeff_derivative]
  exact ha

private theorem Integral.hanna03 (A : PowerSeries ℚ) (hc : constantCoeff A = 1)
    (he : derivative A = (A.subst (X * derivative A)) ^ 2) : ∀ n, IntegralAt A n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact Integral.zero hc
    | succ n =>
      unfold IntegralAt
      rw [← facCoeff_derivative A n, he]
      apply Integral.pow
      intro i hi
      exact Integral.subst (fun j hj => ih j (by omega))
        (fun j hj => Integral.deriv (ih (j+1) (by omega)))

-- The equation determines the next coefficient from the preceding coefficients.

private theorem hannaCoeffMulCongr {F G U V : PowerSeries ℚ} {n : ℕ}
    (h₁ : ∀ i ≤ n, coeff i F = coeff i G)
    (h₂ : ∀ i ≤ n, coeff i U = coeff i V) :
    coeff n (F * U) = coeff n (G * V) := by
  rw [coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  intro ij hij
  have hs := Finset.mem_antidiagonal.mp hij
  rw [h₁ ij.1 (by omega), h₂ ij.2 (by omega)]

private theorem hannaCoeffPowCongr {F G : PowerSeries ℚ} {n : ℕ}
    (h : ∀ i ≤ n, coeff i F = coeff i G) (m : ℕ) :
    ∀ i ≤ n, coeff i (F ^ m) = coeff i (G ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    intro i hi
    rw [pow_succ, pow_succ]
    exact hannaCoeffMulCongr (fun j hj => ih j (hj.trans hi)) (fun j hj => h j (hj.trans hi))

private theorem hannaInnerHasSubst (A : PowerSeries ℚ) :
    HasSubst (X * derivative (R := ℚ) A) :=
  HasSubst.X'.mul_left

private theorem hannaCoeffInnerCongr {F G : PowerSeries ℚ} {n : ℕ}
    (h : ∀ i ≤ n, coeff i F = coeff i G) :
    ∀ i ≤ n, coeff i (X * derivative (R := ℚ) F) =
      coeff i (X * derivative (R := ℚ) G) := by
  intro i hi
  cases i with
  | zero => simp [coeff_zero_eq_constantCoeff]
  | succ i =>
    rw [coeff_succ_X_mul, coeff_succ_X_mul, coeff_derivative, coeff_derivative, h _ hi]

private noncomputable def hannaRhs (A : PowerSeries ℚ) : PowerSeries ℚ :=
  (A.subst (X * derivative (R := ℚ) A)) ^ 2

private theorem hannaCoeffRhsCongr {F G : PowerSeries ℚ} {n : ℕ}
    (h : ∀ i ≤ n, coeff i F = coeff i G) :
    coeff n (hannaRhs F) = coeff n (hannaRhs G) := by
  unfold hannaRhs
  apply hannaCoeffPowCongr _ 2 n le_rfl
  intro i hi
  rw [coeff_subst' (hannaInnerHasSubst F), coeff_subst' (hannaInnerHasSubst G)]
  apply finsum_congr
  intro m
  by_cases hm : m ≤ i
  · rw [h m (hm.trans hi), hannaCoeffPowCongr (hannaCoeffInnerCongr h) m i hi]
  · simp [mul_pow, coeff_X_pow_mul', hm]

private noncomputable def hannaNext (n : ℕ) (f : (i : ℕ) → i < n → ℚ) : ℚ :=
  match n with
  | 0 => 1
  | k + 1 =>
    coeff k (hannaRhs (mk fun i => if h : i < k + 1 then f i h else 0)) / (k + 1 : ℚ)

private noncomputable def hannaCoeff (n : ℕ) : ℚ :=
  Nat.strongRecOn n hannaNext

private theorem hannaCoeffRec (n : ℕ) :
    hannaCoeff n = hannaNext n (fun i _ => hannaCoeff i) := by
  unfold hannaCoeff
  exact Nat.strongRecOn_eq hannaNext n

private theorem hannaSeriesProperty : hannaA232686Series (mk hannaCoeff) := by
  refine ⟨?_, ?_⟩
  · rw [constantCoeff_mk, hannaCoeffRec]
    rfl
  · apply PowerSeries.ext
    intro n
    change coeff n (derivative (R := ℚ) (mk hannaCoeff)) = coeff n (hannaRhs (mk hannaCoeff))
    rw [coeff_derivative, coeff_mk, hannaCoeffRec (n + 1)]
    change (coeff n (hannaRhs (mk fun i => if i < n + 1 then hannaCoeff i else 0)) /
      (n + 1 : ℚ)) * (n + 1 : ℚ) = _
    rw [div_mul_cancel₀ _ (by positivity : (n + 1 : ℚ) ≠ 0)]
    apply hannaCoeffRhsCongr
    intro i hi
    simp [hi]

theorem hannaSeries_existsUnique : ∃! A : PowerSeries ℚ, hannaA232686Series A := by
  refine ⟨mk hannaCoeff, hannaSeriesProperty, ?_⟩
  intro A hA
  apply PowerSeries.ext
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨hA₀, hA'⟩ := hA
    cases n with
    | zero => rw [coeff_zero_eq_constantCoeff, hA₀,
        hannaSeriesProperty.1]
    | succ n =>
      change derivative (R := ℚ) A = hannaRhs A at hA'
      have hB' : derivative (R := ℚ) (mk hannaCoeff) = hannaRhs (mk hannaCoeff) :=
        hannaSeriesProperty.2
      apply mul_right_cancel₀ (by positivity : (n + 1 : ℚ) ≠ 0)
      rw [← coeff_derivative, ← coeff_derivative, hA', hB']
      exact hannaCoeffRhsCongr (fun i hi => ih i (by omega))

open scoped BigOperators

def hannaScaledMul (a b : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ ij ∈ Finset.antidiagonal n, (n.choose ij.1 : ℤ) * a ij.1 * b ij.2

theorem hannaScaledMul_dvd_of {a b : ℕ → ℤ} {n : ℕ} {d : ℤ}
    (h : ∀ i j, i + j = n → d ∣ (n.choose i : ℤ) * a i * b j) :
    d ∣ hannaScaledMul a b n :=
  Finset.dvd_sum fun ij hij => h ij.1 ij.2 (Finset.mem_antidiagonal.mp hij)

theorem hannaPowMulDvd {x y : ℤ} {r s t : ℕ} (hx : (2 : ℤ) ^ r ∣ x)
    (hy : (2 : ℤ) ^ s ∣ y) (h : t ≤ r + s) : (2 : ℤ) ^ t ∣ x * y := by
  have hxy := mul_dvd_mul hx hy
  rw [← pow_add] at hxy
  exact (pow_dvd_pow 2 h).trans hxy

def hannaSquare (a : ℕ → ℤ) : ℕ → ℤ
  | 0 => a 0 * a 0
  | m + 1 => 2 * hannaScaledMul a (fun j => a (j + 1)) m

def hannaExponent (j : ℕ) : ℕ :=
  if j = 1 ∨ j = 3 then j / 2 else (j + 1) / 2

theorem hannaSquare_two {a : ℕ → ℤ} (h₀ : a 0 = 1) (h₁ : a 1 = 1) (h₂ : a 2 = 2) :
    hannaSquare a 2 = 6 := by
  change 2 * hannaScaledMul a (fun j => a (j + 1)) 1 = 6
  have hs : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  norm_num [hannaScaledMul, hs, h₀, h₁, h₂]

private theorem hannaSquare_four {a : ℕ → ℤ} (h₀ : a 0 = 1) (h₁ : a 1 = 1)
    (h₂ : a 2 = 2) (h₃ : a 3 = 14) (h₄ : (2 : ℤ) ^ ((4 : ℕ) / 2) ∣ a 4) :
    (2 : ℤ) ^ ((4 : ℕ) / 2 + 1) ∣ hannaSquare a 4 := by
  change 8 ∣ 2 * hannaScaledMul a (fun j => a (j + 1)) 3
  have hs : Finset.antidiagonal 3 = {(0, 3), (1, 2), (2, 1), (3, 0)} := by decide
  have hsum : hannaScaledMul a (fun j => a (j + 1)) 3 = a 4 + 68 := by
    norm_num [hannaScaledMul, hs, h₀, h₁, h₂, h₃, Nat.choose_succ_succ]
  obtain ⟨z, hz⟩ := h₄
  rw [hsum, hz]
  refine ⟨z + 17, ?_⟩
  ring

theorem hannaSquare_dvd {a : ℕ → ℤ} {m : ℕ}
    (h₀ : a 0 = 1) (h₁ : a 1 = 1) (h₂ : a 2 = 2) (h₃ : a 3 = 14)
    (ha : ∀ i ≤ m, (2 : ℤ) ^ hannaExponent i ∣ a i) (hm : 0 < m) (hm₂ : m ≠ 2) :
    (2 : ℤ) ^ (m / 2 + 1) ∣ hannaSquare a m := by
  by_cases hm₄ : m = 4
  · subst m
    exact hannaSquare_four h₀ h₁ h₂ h₃ (ha 4 le_rfl)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  change (2 : ℤ) ^ ((k + 1) / 2 + 1) ∣ 2 * hannaScaledMul a (fun j => a (j + 1)) k
  rw [pow_succ, mul_comm (2 : ℤ)]
  apply mul_dvd_mul _ (dvd_refl 2)
  apply hannaScaledMul_dvd_of
  intro i j hij
  have hi : i ≤ k + 1 := by omega
  have hj : j + 1 ≤ k + 1 := by omega
  by_cases he : (i = 1 ∨ i = 3) ∧ (j + 1 = 1 ∨ j + 1 = 3)
  · have hi₃ : i = 3 := by omega
    have hj₂ : j = 2 := by omega
    have hk₅ : k = 5 := by omega
    subst i j k
    norm_num [h₃, Nat.choose_succ_succ]
  · have hbound : (k + 1) / 2 ≤ hannaExponent i + hannaExponent (j + 1) := by
      unfold hannaExponent
      split_ifs <;> omega
    have hd := hannaPowMulDvd (ha i hi) (ha (j + 1) hj) hbound
    rw [mul_assoc]
    exact dvd_mul_of_dvd_right hd _

def hannaInner (a : ℕ → ℤ) (i : ℕ) : ℤ := (i : ℤ) * a i

-- Differentiate each factorial-normalized power to obtain the Bell recurrence.
def hannaBell (b : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, n => if n = 0 then 1 else 0
  | _ + 1, 0 => 0
  | m + 1, n + 1 => hannaScaledMul (fun i => b (i + 1)) (hannaBell b m) n

theorem hannaBell_one {b : ℕ → ℤ} (h₀ : b 0 = 0) (n : ℕ) : hannaBell b 1 n = b n := by
  cases n with
  | zero => simpa [hannaBell] using h₀.symm
  | succ n =>
    change hannaScaledMul (fun i => b (i + 1)) (hannaBell b 0) n = b (n + 1)
    unfold hannaScaledMul
    rw [Finset.sum_eq_single (n, 0)]
    · simp [hannaBell]
    · rintro ⟨i, j⟩ hij hne
      have h : i + j = n := Finset.mem_antidiagonal.mp hij
      have hj : j ≠ 0 := by
        intro hj
        apply hne
        exact Prod.ext (by omega) hj
      simp [hannaBell, hj]
    · simp

theorem hannaInner_dvd {a : ℕ → ℤ} {i : ℕ} (ha : (2 : ℤ) ^ hannaExponent i ∣ a i) :
    (2 : ℤ) ^ (i / 2) ∣ hannaInner a i := by
  have h : i / 2 ≤ hannaExponent i := by unfold hannaExponent; split_ifs <;> omega
  exact dvd_mul_of_dvd_right ((pow_dvd_pow 2 h).trans ha) _

theorem hannaBell_dvd {b : ℕ → ℤ} (m n : ℕ)
    (hb : ∀ i ≤ n, (2 : ℤ) ^ (i / 2) ∣ b i) :
    (2 : ℤ) ^ ((n - m + 1) / 2) ∣ hannaBell b m n := by
  induction m generalizing n with
  | zero => cases n <;> simp [hannaBell]
  | succ m ih =>
    cases n with
    | zero => simp [hannaBell]
    | succ n =>
      change (2 : ℤ) ^ (((n + 1) - (m + 1) + 1) / 2) ∣
        hannaScaledMul (fun i => b (i + 1)) (hannaBell b m) n
      apply hannaScaledMul_dvd_of
      intro i j hij
      have hi := hb (i + 1) (by omega)
      have hj := ih j (fun k hk => hb k (by omega))
      have hbound : ((n + 1 - (m + 1) + 1) / 2) ≤ (i + 1) / 2 + (j - m + 1) / 2 := by omega
      rw [mul_assoc]
      exact dvd_mul_of_dvd_right (hannaPowMulDvd hi hj hbound) _

private theorem hannaBell_two {b : ℕ → ℤ} (h₀ : b 0 = 0) (n : ℕ) :
    hannaBell b 2 (n + 1) = hannaScaledMul (fun i => b (i + 1)) b n := by
  change hannaScaledMul (fun i => b (i + 1)) (hannaBell b 1) n = _
  rw [show hannaBell b 1 = b from funext (hannaBell_one h₀)]

-- At degree four or six, both positive block sizes may be exceptional.
private theorem hannaBell_two_four {a : ℕ → ℤ} (h₁ : a 1 = 1) (h₂ : a 2 = 2) (h₃ : a 3 = 14) :
    (2 : ℤ) ^ ((4 : ℕ) / 2) ∣ hannaBell (hannaInner a) 2 4 := by
  rw [hannaBell_two (by simp [hannaInner]) 3]
  have hs : Finset.antidiagonal 3 = {(0, 3), (1, 2), (2, 1), (3, 0)} := by decide
  norm_num [hannaScaledMul, hannaInner, hs, h₁, h₂, h₃, Nat.choose_succ_succ]

private theorem hannaBell_two_six {a : ℕ → ℤ} (h₁ : a 1 = 1) (h₂ : a 2 = 2) (h₃ : a 3 = 14)
    (h₅ : (2 : ℤ) ^ hannaExponent 5 ∣ a 5) :
    (2 : ℤ) ^ ((6 : ℕ) / 2) ∣ hannaBell (hannaInner a) 2 6 := by
  rw [hannaBell_two (by simp [hannaInner]) 5]
  have hs : Finset.antidiagonal 5 = {(0, 5), (1, 4), (2, 3), (3, 2), (4, 1), (5, 0)} := by decide
  have hsum : hannaScaledMul (fun i => hannaInner a (i + 1)) (hannaInner a) 5 =
      30 * a 5 + 240 * a 4 + 17640 := by
    norm_num [hannaScaledMul, hannaInner, hs, h₁, h₂, h₃, Nat.choose_succ_succ]
    ring
  obtain ⟨z, hz⟩ := h₅
  change a 5 = 8 * z at hz
  rw [hsum, hz]
  refine ⟨30 * z + 30 * a 4 + 2205, ?_⟩
  change 30 * (8 * z) + 240 * a 4 + 17640 = 8 * (30 * z + 30 * a 4 + 2205)
  ring

theorem hannaBell_two_dvd {a : ℕ → ℤ} {n : ℕ} (h₁ : a 1 = 1) (h₂ : a 2 = 2) (h₃ : a 3 = 14)
    (ha : ∀ i ≤ n, (2 : ℤ) ^ hannaExponent i ∣ a i) (hn : 3 ≤ n) :
    (2 : ℤ) ^ (n / 2) ∣ hannaBell (hannaInner a) 2 n := by
  by_cases hpar : n % 2 = 0
  · by_cases h₄ : n = 4
    · subst n
      exact hannaBell_two_four h₁ h₂ h₃
    by_cases h₆ : n = 6
    · subst n
      exact hannaBell_two_six h₁ h₂ h₃ (ha 5 (by omega))
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [hannaBell_two (by simp [hannaInner]) k]
    apply hannaScaledMul_dvd_of
    intro i j hij
    by_cases hj : j = 0
    · simp [hj, hannaInner]
    have hbound : (k + 1) / 2 ≤ hannaExponent (i + 1) + hannaExponent j := by
      unfold hannaExponent
      split_ifs <;> omega
    have hi := dvd_mul_of_dvd_right (ha (i + 1) (by omega)) (i + 1 : ℤ)
    have hj' := dvd_mul_of_dvd_right (ha j (by omega)) (j : ℤ)
    rw [mul_assoc]
    exact dvd_mul_of_dvd_right (hannaPowMulDvd hi hj' hbound) _
  · rw [show n / 2 = (n - 2 + 1) / 2 by omega]
    exact hannaBell_dvd 2 n (fun i hi => hannaInner_dvd (ha i hi))

def hannaSum (a : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ m ∈ Finset.range (n + 1), hannaSquare a m * hannaBell (hannaInner a) m n

private theorem hannaInitialCoeffs {a : ℕ → ℤ} (h₀ : a 0 = 1)
    (hrec : ∀ n, a (n + 1) = hannaSum a n) : a 1 = 1 ∧ a 2 = 2 ∧ a 3 = 14 := by
  have hs₀ : Finset.antidiagonal 0 = {(0, 0)} := by decide
  have hs₁ : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  have h₁ : a 1 = 1 := by
    rw [hrec 0]
    norm_num [hannaSum, hannaSquare, hannaBell, h₀]
  have h₂ : a 2 = 2 := by
    rw [hrec 1]
    norm_num [hannaSum, hannaSquare, hannaBell, hannaScaledMul, hannaInner,
      Finset.sum_range_succ, hs₀, h₀, h₁]
  have h₃ : a 3 = 14 := by
    rw [hrec 2]
    norm_num [hannaSum, hannaSquare, hannaBell, hannaScaledMul, hannaInner,
      Finset.sum_range_succ, hs₀, hs₁, h₀, h₁, h₂]
  exact ⟨h₁, h₂, h₃⟩

theorem hannaRecurrence_dvd {a : ℕ → ℤ} (h₀ : a 0 = 1)
    (hrec : ∀ n, a (n + 1) = hannaSum a n) (n : ℕ) : (2 : ℤ) ^ hannaExponent n ∣ a n := by
  obtain ⟨h₁, h₂, h₃⟩ := hannaInitialCoeffs h₀ hrec
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | _ | _ | n
    · norm_num [hannaExponent, h₀]
    · norm_num [hannaExponent, h₁]
    · norm_num [hannaExponent, h₂]
    · norm_num [hannaExponent, h₃]
    change (2 : ℤ) ^ hannaExponent (n + 3 + 1) ∣ a (n + 3 + 1)
    have ha : ∀ i ≤ n + 3, (2 : ℤ) ^ hannaExponent i ∣ a i := fun i hi => ih i (by omega)
    rw [hrec, hannaExponent, ite_eq_right (by omega),
      show (n + 3 + 1 + 1) / 2 = (n + 3) / 2 + 1 by omega]
    apply Finset.dvd_sum
    intro m hm
    have hmn : m ≤ n + 3 := by simpa using hm
    rcases eq_or_ne m 0 with rfl | hm₀
    · simp [hannaBell]
    rcases eq_or_ne m 2 with rfl | hm₂
    · rw [hannaSquare_two h₀ h₁ h₂]
      have h6 : (2 : ℤ) ^ (1 : ℕ) ∣ (6 : ℤ) := by norm_num
      exact hannaPowMulDvd h6 (hannaBell_two_dvd h₁ h₂ h₃ ha (by omega)) (by omega)
    have hd := hannaSquare_dvd h₀ h₁ h₂ h₃ (fun i hi => ha i (hi.trans hmn)) (by omega) hm₂
    have hb := hannaBell_dvd m (n + 3) (fun i hi => hannaInner_dvd (ha i hi))
    exact hannaPowMulDvd hd hb (by omega)

private theorem hannaSquare_cast {A : PowerSeries ℚ} {a : ℕ → ℤ}
    (ha : ∀ i, facCoeff A i = (a i : ℚ)) (m : ℕ) :
    facCoeff (A ^ 2) m = (hannaSquare a m : ℚ) := by
  cases m with
  | zero =>
    have h₀ : constantCoeff A = (a 0 : ℚ) := by
      simpa [facCoeff, coeff_zero_eq_constantCoeff] using ha 0
    simp [facCoeff, hannaSquare, coeff_zero_eq_constantCoeff, h₀, pow_two]
  | succ m =>
    have hp : derivative (R := ℚ) (A ^ 2) = (2 : ℕ) * (A * derivative (R := ℚ) A) := by
      rw [derivative_pow]
      norm_num [mul_assoc]
    have hc : facCoeff ((2 : ℕ) * (A * derivative (R := ℚ) A)) m =
        2 * facCoeff (A * derivative (R := ℚ) A) m := by
      unfold facCoeff
      rw [coeff_natCast_mul]
      push_cast
      ring
    rw [← facCoeff_derivative, hp, hc, facCoeff_mul, hannaSquare, hannaScaledMul]
    push_cast
    simp_rw [facCoeff_derivative, ha]

private theorem hannaBell_cast {A : PowerSeries ℚ} {a : ℕ → ℤ}
    (ha : ∀ i, facCoeff A i = (a i : ℚ)) (m n : ℕ) :
    bellQ (X * derivative (R := ℚ) A) n m = (hannaBell (hannaInner a) m n : ℚ) := by
  induction m generalizing n with
  | zero =>
    cases n <;> simp [bellQ, facCoeff, hannaBell, coeff_one]
  | succ m ih =>
    cases n with
    | zero => simp [bellQ, facCoeff, hannaBell, coeff_zero_eq_constantCoeff]
    | succ n =>
      rw [bellQ_succ, hannaBell, hannaScaledMul]
      push_cast
      simp_rw [facCoeff_X_derivative, ha, ih, hannaInner, Int.cast_mul, Int.cast_natCast]

private theorem hannaRecurrence {A : PowerSeries ℚ} {a : ℕ → ℤ}
    (hA : hannaA232686Series A) (ha : ∀ i, facCoeff A i = (a i : ℚ)) (n : ℕ) :
    a (n + 1) = hannaSum a n := by
  apply Int.cast_injective (α := ℚ)
  have he : derivative (R := ℚ) A = (A ^ 2).subst (X * derivative (R := ℚ) A) := by
    rw [subst_pow (hannaInnerHasSubst A)]
    exact hA.2
  rw [← ha, ← facCoeff_derivative, he, facCoeff_subst_bell, hannaSum]
  push_cast
  simp_rw [hannaSquare_cast ha, hannaBell_cast ha]

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨hannaSeries_existsUnique, ?_⟩
  intro A hA
  have hInt : ∀ n, ∃ z : ℤ, facCoeff A n = (z : ℚ) := Integral.hanna03 A hA.1 hA.2
  choose a ha using hInt
  have h₀ : a 0 = 1 := by
    have hz : (a 0 : ℚ) = 1 := (ha 0).symm.trans (by
      simp [facCoeff, coeff_zero_eq_constantCoeff, hA.1])
    exact_mod_cast hz
  refine ⟨a, ha, ?_⟩
  intro k n hk hn
  have hd := hannaRecurrence_dvd h₀ (hannaRecurrence hA ha) n
  rw [hannaExponent, ite_eq_right (by omega)] at hd
  exact (pow_dvd_pow 2 (show k ≤ (n + 1) / 2 by omega)).trans hd
