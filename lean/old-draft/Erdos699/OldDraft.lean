import Erdos699
import Mathlib.Tactic.FieldSimp

namespace Erdos699.OldDraft

set_option maxRecDepth 20000

/-- The index exclusion and rough-part estimate quoted from van Doorn and Rocca. -/
structure IndexInputs : Prop where
  index : ∀ {n i j}, Bad n i j → i ≤ 1475
  rough : ∀ {n i j}, Bad n i j → 4 ≤ i → i ≤ 1475 →
    (roughPart i (n.choose i))^(roughDenominator i) < n^(roughNumerator i)

private theorem small_compare {a b : ℕ} (h : a*7 < b) : ((2:ℝ)^a)^7 < (2:ℝ)^b := by
  rw [← pow_mul]
  exact pow_lt_pow_right₀ (by norm_num : 1 < (2:ℝ)) h

/-- Numerical specialization of the finite-index reduction. Keeping the base
symbolic avoids expanding a million-bit power inside a real expression. -/
private theorem specialize_bound {n M E L : ℕ} (hL : 11*M ≤ L) (hs : L*7 < E) (hb : 12*63+(33+L)*70 ≤ E*3) {K : ℝ} (hM : M ≤ 1475) (hK : 1 ≤ K)
    (cases : n ≤ (M^M)^7 ∨ (n:ℝ)^3 < (2*(M:ℝ))^63*K^63*((M:ℝ)^3*(M^M:ℕ))^70) :
    (n:ℝ) < (2:ℝ)^E*K^21 := by
  have two : 1 < (2:ℝ) := by norm_num
  have mb : (M:ℝ) ≤ (2:ℝ)^11 := by exact_mod_cast (show M ≤ 2^11 by omega)
  have mpos : 0 ≤ (M:ℝ) := by positivity
  have c : ((M^M:ℕ):ℝ) ≤ (2:ℝ)^L := calc
    _ = (M:ℝ)^M := by simp
    _ ≤ ((2:ℝ)^11)^M := pow_le_pow_left₀ mpos mb _
    _ = (2:ℝ)^(11*M) := (pow_mul _ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ two.le hL
  rcases cases with small | big
  · have b : (n:ℝ) ≤ (((M^M:ℕ):ℝ))^7 := by exact_mod_cast small
    have posE : 0 ≤ (2:ℝ)^E := pow_nonneg (by norm_num) E
    have last : (2:ℝ)^E ≤ (2:ℝ)^E * K^21 := le_mul_of_one_le_right posE (one_le_pow₀ hK)
    have lim := @small_compare L E hs
    have b2 := pow_le_pow_left₀ (Nat.cast_nonneg (M^M) : 0 ≤ ((M^M:ℕ):ℝ)) c 7
    exact (b.trans b2).trans_lt (lim.trans_le last)
  · have coeff : (2*(M:ℝ))^63 * ((M:ℝ)^3*(M^M:ℕ))^70 ≤ (2:ℝ)^(12*63+(33+L)*70) := by
      have a : 2*(M:ℝ) ≤ (2:ℝ)^12 := by simpa only [pow_succ (2:ℝ) 11, mul_comm] using mul_le_mul_of_nonneg_left mb (by norm_num : (0:ℝ) ≤ 2)
      have b : (M:ℝ)^3 * (M^M:ℕ) ≤ (2:ℝ)^(33+L) := calc
        _ ≤ ((2:ℝ)^11)^3 * (2:ℝ)^L := by gcongr
        _ = _ := by rw [← pow_mul,← pow_add]
      rw [pow_add,pow_mul,pow_mul]
      gcongr
    have cube : (n:ℝ)^3 < ((2:ℝ)^E*K^21)^3 := calc
      _ < (2*(M:ℝ))^63*K^63*((M:ℝ)^3*(M^M:ℕ))^70 := big
      _ = ((2*(M:ℝ))^63*((M:ℝ)^3*(M^M:ℕ))^70)*K^63 := by ac_rfl
      _ ≤ (2:ℝ)^(12*63+(33+L)*70)*K^63 := mul_le_mul_of_nonneg_right coeff (by positivity)
      _ ≤ (2:ℝ)^(E*3)*K^63 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact pow_le_pow_right₀ two.le hb
      _ = _ := by rw [mul_pow,pow_mul,← pow_mul K]
    by_contra! opp
    exact cube.not_ge (pow_le_pow_left₀ (by positivity) opp 3)

def oldExponent : ℕ := 400000
def oldMaxIndex : ℕ := 1475
attribute [irreducible] oldExponent oldMaxIndex

noncomputable def highBound (K : ℝ) := (2:ℝ)^oldExponent*K^21
attribute [irreducible] highBound

theorem higher_index {n i j : ℕ} {K : ℝ} (abc : RationalABC K)
    (inputs : IndexInputs) (bad : Bad n i j) (hi : 4 ≤ i) :
    (n:ℝ) < highBound K := by
  have m : oldMaxIndex = 1475 := by unfold oldMaxIndex; rfl
  have branch := middle_from_rough (M := oldMaxIndex) abc bad hi (m ▸ inputs.index bad)
    (inputs.rough bad hi (inputs.index bad)) (paper_margin hi)
  have hs : 16225*7 < oldExponent := by unfold oldExponent; decide
  have hb : 12*63+16258*70 ≤ oldExponent*3 := by unfold oldExponent; decide
  have result := @specialize_bound n oldMaxIndex oldExponent 16225 (by rw [m]) hs hb K m.le abc.1 branch
  unfold highBound
  exact result



/-- Combine the cubic estimate with the higher-index branch. -/
theorem row_bound_of_cubic {n i j : ℕ} {K : ℝ} (abc : RationalABC K)
    (inputs : IndexInputs) (bad : Bad n i j)
    (cubic : i = 3 → (n:ℝ)*(n.gcd j:ℝ)^48 < cubicBound K) :
    (n:ℝ) < max (cubicBound K) (highBound K) := by
  by_cases h : i=3
  · have ij := bad.indices
    have hg : 1 ≤ n.gcd j := Nat.gcd_pos_of_pos_right n (by omega)
    have hr : (1:ℝ) ≤ (n.gcd j:ℝ) := by exact_mod_cast hg
    have le := le_mul_of_one_le_right (Nat.cast_nonneg n) (one_le_pow₀ hr : 1 ≤ (n.gcd j:ℝ)^48)
    exact (le.trans_lt (cubic h)).trans_le (le_max_left _ _)
  · exact (higher_index abc inputs bad (by have := bad.three_le; omega)).trans_le (le_max_right _ _)


/-- Absorb both branches into one power of two after fixing the abc constant. -/
private theorem tower_comparison (H D : ℕ) (h : D ≤ 900+48*H) :
    max ((2:ℝ)^900*((2:ℝ)^H)^69) ((2:ℝ)^D*((2:ℝ)^H)^21)
      ≤ (2:ℝ)^(900+69*H) := by
  apply max_le
  · rw [← pow_mul,← pow_add,Nat.mul_comm H 69]
  · rw [← pow_mul,← pow_add]
    apply pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    omega


theorem explicit_row_bound_of_cubic {n i j H : ℕ} (lower : 2^14 ≤ H)
    (abc : RationalABC ((2:ℝ)^H)) (inputs : IndexInputs) (bad : Bad n i j)
    (cubic : i=3 → (n:ℝ)*(n.gcd j:ℝ)^48 < cubicBound ((2:ℝ)^H)) :
    (n:ℝ) < (2:ℝ)^(900+69*H) := by
  have h : oldExponent ≤ 900+48*H := by unfold oldExponent; omega
  have joined := row_bound_of_cubic abc inputs bad cubic
  unfold cubicBound highBound at joined
  exact joined.trans_le (tower_comparison H oldExponent h)

theorem towerExponent_large {t : ℕ} (ht : 14 ≤ t) : (2:ℕ)^14 ≤ 2^t :=
  Nat.pow_le_pow_right (by decide) ht


/-- Cancel the radical in the tenth power of a height/radical estimate. -/
private theorem clear_abc {L R H C K : ℝ} (hR : 0 < R) (hH : 0 ≤ H)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (abc : H^9 ≤ K^9*R^10)
    (estimate : L*R^10 ≤ C*H^10) : L ≤ C*K^9*H := by
  apply le_of_not_gt
  intro opp
  have bound : L*R^10 ≤ (C*K^9*H)*R^10 := calc
    _ ≤ C*H^10 := estimate
    _ = (C*H)*H^9 := by ring
    _ ≤ (C*H)*(K^9*R^10) := by gcongr
    _ = _ := by ring
  exact bound.not_gt (mul_lt_mul_of_pos_right opp (pow_pos hR 10))

/-- Deduce the two elimination inequalities from the two triples in
Section 3. All exponents are integers; the height bounds are squared. -/
private theorem cubic_height_step {n s P Q H₁ H₂ R₁ R₂ K a b c d : ℝ}
    (hn : 0 < n) (hs : 0 ≤ s) (hp : 0 < P) (hq : 0 < Q) (hk : 0 < K)
    (h₁ : 0 < H₁) (h₂ : 0 < H₂) (r₁ : 0 < R₁) (r₂ : 0 < R₂)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (abc₁ : H₁^9 ≤ K^9*R₁^10) (abc₂ : H₂^9 ≤ K^9*R₂^10)
    (ratio₁ : P*R₁ ≤ a*H₁) (height₁ : H₁^2*P^3*Q ≤ b^2*n^6)
    (ratio₂ : n*s^2*R₂^2 ≤ c^2*Q^2*H₂^2)
    (height₂ : H₂^2*s^4 ≤ d^2*n^4*P*Q) :
    P^23*Q ≤ (a^20*b^2)*K^18*n^6 ∧
    n^6*s^24 ≤ (c^20*d^2)*K^18*P*Q^21 := by
  have e₁ : P^10 ≤ a^10*K^9*H₁ := by
    apply clear_abc r₁ h₁.le (by positivity) hk.le abc₁
    simpa [mul_pow] using pow_le_pow_left₀ (by positivity) ratio₁ 10
  have e₂ : n^5*s^10 ≤ (c^10*Q^10)*K^9*H₂ := by
    apply clear_abc r₂ h₂.le (by positivity) hk.le abc₂
    have hh := pow_le_pow_left₀ (by positivity) ratio₂ 5
    simpa only [mul_pow,←pow_mul] using hh
  constructor
  · calc
      _ = (P^10)^2 * (P^3*Q) := by ring
      _ ≤ (a^10*K^9*H₁)^2 * (P^3*Q) := by gcongr
      _ = (a^20*K^18)*(H₁^2*P^3*Q) := by ring
      _ ≤ (a^20*K^18)*(b^2*n^6) := by gcongr
      _ = _ := by ring
  · by_contra! opp
    have bound : (n^6*s^24)*n^4 ≤ ((c^20*d^2)*K^18*P*Q^21)*n^4 := calc
      _ = (n^5*s^10)^2*s^4 := by ring
      _ ≤ ((c^10*Q^10)*K^9*H₂)^2*s^4 := by gcongr
      _ = (c^20*Q^20*K^18)*(H₂^2*s^4) := by ring
      _ ≤ (c^20*Q^20*K^18)*(d^2*n^4*P*Q) := by gcongr
      _ = _ := by ring
    exact bound.not_gt (mul_lt_mul_of_pos_right opp (pow_pos hn 4))


private theorem choose_three_product (n : ℕ) :
    n.choose 3 * 6 = n*(n-1)*(n-2) := by
  have first := Nat.choose_succ_right_eq n 2
  have second := Nat.choose_succ_right_eq n 1
  simp only [Nat.choose_one_right] at second
  calc
    _ = (n.choose 3 * 3)*2 := by ring
    _ = (n.choose 2 * 2)*(n-2) := by rw [first]; ac_rfl
    _ = _ := by rw [second]

/-- At n, n-1 and n-2 the only odd prime power for which the
cubic coefficient need not be divisible by its base is 3¹. -/
theorem cubic_active {n r p k : ℕ} (hr : r ≤ 2) (hp : p.Prime) (odd : 3 ≤ p)
    (hk : 0 < k) (div : p^k ∣ n-r) (active : p ≠ 3 ∨ 2 ≤ k) :
    p ∣ n.choose 3 := by
  have prod : p^k ∣ n.choose 3*6 := by
    rw [choose_three_product]
    have cases : r=0 ∨ r=1 ∨ r=2 := by omega
    rcases cases with rfl|rfl|rfl
    · simp only [Nat.sub_zero] at div
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left div _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right div _) _
    · exact dvd_mul_of_dvd_right div _
  by_cases h3 : p=3
  · subst p
    have kk : 2 ≤ k := by omega
    have nine := (pow_dvd_pow 3 kk).trans prod
    change 9 ∣ n.choose 3 * 6 at nine
    omega
  · have pp := (dvd_pow_self p (by omega : k ≠ 0)).trans prod
    rcases hp.dvd_mul.mp pp with h | h
    · exact h
    · have split := hp.dvd_mul.mp (show p ∣ 2*3 from h)
      rcases split with h | h
      · have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
      · have := Nat.le_of_dvd (by decide : 0 < 3) h; omega

theorem cubic_label {n j p k r : ℕ} (bad : Bad n 3 j) (hr : r ≤ 2)
    (hp : p.Prime) (odd : 3 ≤ p) (hk : 0 < k) (div : p^k ∣ n-r)
    (active : p ≠ 3 ∨ 2 ≤ k) : j % p^k ≤ r := by
  have hi := bad.indices
  have hh := bad.half
  have eq := (Nat.modEq_iff_dvd' (by omega : r ≤ n)).2 div
  have hpow : p^1 ≤ p^k := Nat.pow_le_pow_right (by omega) hk
  simp only [pow_one] at hpow
  have lab := bad.residue_le hp (cubic_active hr hp odd hk div active) odd hk
  rw [← eq, Nat.mod_eq_of_lt (by omega : r < p^k)] at lab
  exact lab

/-- The divisibility at D used to construct the first cubic triple. -/
theorem cubic_D_dvd {n j : ℕ} (bad : Bad n 3 j) (even : 2 ∣ n) :
    n-1 ∣ 3*j*(n-j) := by
  have hi := bad.indices
  have hh := bad.half
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).2
  intro p k hp div
  by_cases zero : k=0
  · simp [zero]
  have hk : 0 < k := by omega
  have base := (dvd_pow_self p zero).trans div
  have odd : 3 ≤ p := by
    have := hp.two_le
    by_contra! h
    have eq : p=2 := by omega
    subst p
    omega
  by_cases exception : p=3 ∧ k=1
  · obtain ⟨rfl,rfl⟩ := exception
    simpa only [pow_one] using (dvd_mul_of_dvd_left (dvd_mul_right 3 j) (n-j))
  have label := cubic_label bad (by decide : 1 ≤ 2) hp odd hk div (by omega)
  by_cases z : j % p^k = 0
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero z) _) _
  · have ej := Nat.le_antisymm label (Nat.pos_of_ne_zero z)
    have en := (Nat.modEq_iff_dvd' (by omega : 1 ≤ n)).2 div
    have pp : p^1 ≤ p^k := Nat.pow_le_pow_right (by omega) hk
    simp only [pow_one] at pp
    have eq : Nat.ModEq (p^k) j n := by
      change j % p^k = n % p^k
      rw [ej,← en,Nat.mod_eq_of_lt (by omega : 1 < p^k)]
    exact dvd_mul_of_dvd_right ((Nat.modEq_iff_dvd' (by omega : j ≤ n)).1 eq) _


private theorem row_divides {n j A : ℕ} (bad : Bad n 3 j) (four : ¬4 ∣ n)
    (three : 3 ∣ A) (two : 2 ∣ A ∨ ¬2 ∣ n) : n ∣ A*j := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).2
  intro p k hp div
  by_cases zero : k=0
  · simp [zero]
  have hk : 0 < k := by omega
  by_cases eq : p=2
  · subst p
    have kk : k=1 := by
      by_contra! h
      exact four ((pow_dvd_pow 2 (by omega : 2 ≤ k)).trans div)
    subst k
    simp only [pow_one] at div ⊢
    exact dvd_mul_of_dvd_left (two.resolve_right (fun h => h div)) _
  have odd : 3 ≤ p := by have := hp.two_le; omega
  by_cases ex : p=3 ∧ k=1
  · obtain ⟨rfl,rfl⟩ := ex
    simpa only [pow_one] using dvd_mul_of_dvd_left three j
  have lab := cubic_label bad (by decide : 0 ≤ 2) hp odd hk
    (by simpa using div : p^k ∣ n-0) (by omega)
  exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (Nat.eq_zero_of_le_zero lab)) _

private theorem even_row {n j : ℕ} (bad : Bad n 3 j) : 2 ∣ n := by
  by_contra odd
  have hi := bad.indices
  have hh := bad.half
  obtain ⟨m,hm⟩ := row_divides bad (by omega) (dvd_refl 3) (Or.inr odd)
  have bound : m < 2 := by
    by_contra! h
    have := Nat.mul_le_mul_left n h
    omega
  have mone : m=1 := by
    rcases Nat.eq_zero_or_pos m with h|h
    · simp [h] at hm; omega
    · omega
  have row : 3*j=n := by simpa [mone] using hm
  obtain ⟨p,hp,dvd⟩ := Nat.exists_prime_and_dvd (by omega : n-2 ≠ 1)
  have large : 5 ≤ p := by
    have := hp.two_le
    by_contra! h
    have cases : p=2 ∨ p=3 ∨ p=4 := by omega
    rcases cases with rfl|rfl|rfl
    · omega
    · omega
    · exact (by decide : ¬Nat.Prime 4) hp
  have lab := cubic_label bad (by decide : 2 ≤ 2) hp (by omega) (by decide : 0 < 1)
    (by simpa using dvd : p^1 ∣ n-2) (Or.inl (by omega))
  simp only [pow_one] at lab
  have modj : Nat.ModEq p (j%p) j := Nat.mod_modEq _ _
  have modn : Nat.ModEq p 2 n := (Nat.modEq_iff_dvd' (by omega)).2 dvd
  have e := modj.mul_left 3
  rw [row] at e
  have eq := e.trans modn.symm
  have splits : j%p=0 ∨ j%p=1 ∨ j%p=2 := by omega
  rcases splits with h|h|h <;> rw [h] at eq
  · have d := (Nat.modEq_iff_dvd' (by decide : 3*0 ≤ 2)).1 eq
    have := Nat.le_of_dvd (by decide : 0 < 2-3*0) d
    omega
  · have d := (Nat.modEq_iff_dvd' (by decide : 2 ≤ 3*1)).1 eq.symm
    have := Nat.le_of_dvd (by decide : 0 < 3*1-2) d
    omega
  · have d := (Nat.modEq_iff_dvd' (by decide : 2 ≤ 3*2)).1 eq.symm
    have := Nat.le_of_dvd (by decide : 0 < 3*2-2) d
    omega

private theorem column_not_dvd {n j : ℕ} (bad : Bad n 3 j) (even : 2 ∣ n) : ¬j ∣ n := by
  rintro ⟨k,hk⟩
  have hi := bad.indices
  have hh := bad.half
  have jm : j ∣ n := ⟨k,hk⟩
  have cop : (n-1).Coprime j := Nat.Coprime.of_dvd_right jm
    ((Nat.coprime_self_sub_left (by omega : 1 ≤ n)).2 (Nat.coprime_one_left n))
  have diff : n-j = (k-1)*j := by rw [hk,Nat.sub_mul]; simp [Nat.mul_comm]
  have d := cubic_D_dvd bad even
  rw [diff,show 3*j*((k-1)*j) = (3*(k-1)*j)*j by ring] at d
  have fin := cop.dvd_of_dvd_mul_right (cop.dvd_of_dvd_mul_right d)
  have k2 : 2 ≤ k := by
    by_contra! h
    have cases : k=0 ∨ k=1 := by omega
    rcases cases with rfl|rfl <;> simp at hk <;> omega
  have pos : 0 < k-1 := by omega
  have lower := Nat.le_of_dvd (by positivity : 0 < 3*(k-1)) fin
  have four := Nat.mul_le_mul_right k (show 4 ≤ j by omega)
  omega

theorem cubic_row_reduction {n j : ℕ} (bad : Bad n 3 j) :
    4 ∣ n ∧ 4 ≤ j ∧ 2*j < n := by
  have even := even_row bad
  have notdvd := column_not_dvd bad even
  have hi := bad.indices
  have hh := bad.half
  have strict : 2*j < n := by
    by_contra! h
    exact notdvd ⟨2,by omega⟩
  refine ⟨?_,hi,strict⟩
  by_contra four
  obtain ⟨m,hm⟩ := row_divides bad four (by decide : 3 ∣ 6) (Or.inl (by decide))
  have upper : m < 3 := by
    by_contra! h
    have := Nat.mul_le_mul_left n h
    omega
  have cases : m=0 ∨ m=1 ∨ m=2 := by omega
  rcases cases with rfl|rfl|rfl <;> try simp only [Nat.mul_zero,Nat.mul_one] at hm
  · omega
  · exact notdvd ⟨6,by omega⟩
  · exact notdvd ⟨3,by omega⟩


/-- Integrality of m = 3 h (N-h)/(n-1) in the first cubic construction. -/
theorem first_parameter_integral {n j : ℕ} (bad : Bad n 3 j) :
    let s := n.gcd j
    ∃ m : ℕ, 0 < m ∧ m*(n-1) = 3*(j/s)*((n/s)-(j/s)) := by
  dsimp only
  let s := n.gcd j
  have hi := bad.indices
  have hh := bad.half
  have hs : 0 < s := Nat.gcd_pos_of_pos_right n (by omega)
  have en : n/s*s=n := Nat.div_mul_cancel (Nat.gcd_dvd_left n j)
  have ej : j/s*s=j := Nat.div_mul_cancel (Nat.gcd_dvd_right n j)
  have ed : (n/s-j/s)*s=n-j := by rw [Nat.sub_mul,en,ej]
  have cop : (n-1).Coprime s := Nat.Coprime.of_dvd_right (Nat.gcd_dvd_left n j)
    ((Nat.coprime_self_sub_left (by omega : 1 ≤ n)).2 (Nat.coprime_one_left n))
  have div := cubic_D_dvd bad (even_row bad)
  have identity : 3*j*(n-j) = (3*(j/s)*(n/s-j/s))*s*s := by
    calc
      _ = 3*(j/s*s)*((n/s-j/s)*s) := by rw [ej,ed]
      _ = _ := by ring
  rw [identity] at div
  obtain ⟨m,hm⟩ := cop.dvd_of_dvd_mul_right (cop.dvd_of_dvd_mul_right div)
  have jpos : 0 < j/s := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at ej
    omega
  have dpos : 0 < n/s-j/s := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at ed
    omega
  refine ⟨m,?_,by simpa [Nat.mul_comm m] using hm.symm⟩
  by_contra! h
  simp only [Nat.eq_zero_of_le_zero h,Nat.mul_zero] at hm
  have pos : 0 < 3*(j/s)*(n/s-j/s) := by positivity
  omega


/-- Local divisibility at an odd power of a prime dividing T=(n-2)/2. -/
private theorem first_local {n j s N h m p k : ℕ} (bad : Bad n 3 j)
    (hp : p.Prime) (odd : 3 ≤ p) (hk : 0 < k) (div : p^k ∣ n-2)
    (en : N*s=n) (ej : h*s=j)
    (prod : m*(s^2*(n-1)) = 3*j*(n-j))
    (shift : (s^2*m-3)*(n-1)=3*(j-1)*(n-j-1)) :
    p^k ∣ m ∨ (p^k ∣ N-2*h ∧ (p^k)^2 ∣ s^2*m-3) := by
  have hi := bad.indices
  have hh := bad.half
  have pd := (dvd_pow_self p (by omega : k ≠ 0)).trans div
  have cop_s : p.Coprime s := hp.coprime_iff_not_dvd.mpr (by
    intro hps
    have pn : p ∣ n := en ▸ dvd_mul_of_dvd_right hps N
    have diff := Nat.dvd_sub pn pd
    rw [show n-(n-2)=2 by omega] at diff
    have := Nat.le_of_dvd (by decide : 0 < 2) diff
    omega)
  have cop_D : p.Coprime (n-1) := hp.coprime_iff_not_dvd.mpr (by
    intro hpd
    have diff := Nat.dvd_sub hpd pd
    rw [show n-1-(n-2)=1 by omega] at diff
    have := Nat.le_of_dvd (by decide : 0 < 1) diff
    omega)
  have cancel : p^k ∣ 3*j*(n-j) → p^k ∣ m := by
    rw [← prod]
    exact ((cop_s.pow_right 2).mul_right cop_D |>.pow_left k).dvd_of_dvd_mul_right
  by_cases ex : p=3 ∧ k=1
  · obtain ⟨rfl,rfl⟩ := ex
    exact Or.inl (cancel (by simpa only [pow_one] using dvd_mul_of_dvd_left (dvd_mul_right 3 j) (n-j)))
  have lab := cubic_label bad (by decide : 2 ≤ 2) hp odd hk div (by omega)
  have en2 : Nat.ModEq (p^k) 2 n := (Nat.modEq_iff_dvd' (by omega)).2 div
  have lo : p^1 ≤ p^k := Nat.pow_le_pow_right hp.pos hk
  simp only [pow_one] at lo
  have cases : j%p^k=0 ∨ j%p^k=1 ∨ j%p^k=2 := by
    generalize j%p^k = a at lab ⊢
    omega
  rcases cases with z|one|two
  · exact Or.inl (cancel (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero z) _) _))
  · have ej1 : Nat.ModEq (p^k) 1 j := by
      change 1%p^k = j%p^k
      rw [one,Nat.mod_eq_of_lt (by omega)]
    have twice : Nat.ModEq (p^k) (2*j) n := by
      have e := ej1.mul_left 2
      simpa using e.symm.trans (by simpa using en2 : Nat.ModEq (p^k) (2*1) n)
    have diff := (Nat.modEq_iff_dvd' hh).1 twice
    have ident : (N-2*h)*s=n-2*j := by rw [Nat.sub_mul,en,Nat.mul_assoc,ej]
    rw [← ident] at diff
    right
    refine ⟨(cop_s.pow_left k).dvd_of_dvd_mul_right diff,?_⟩
    have d1 := (Nat.modEq_iff_dvd' (by omega : 1 ≤ j)).1 ej1
    have d2 : p^k ∣ n-j-1 := by
      have e : Nat.ModEq (p^k) (j+1) n := by
        simpa using (ej1.symm.add_right 1).trans (by simpa using en2 : Nat.ModEq (p^k) (1+1) n)
      simpa only [Nat.sub_sub] using (Nat.modEq_iff_dvd' (by omega : j+1 ≤ n)).1 e
    apply ((cop_D.pow_left k).pow_left 2).dvd_of_dvd_mul_right
    rw [shift,pow_two,mul_assoc]
    exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul d1 d2) 3
  · have eq : Nat.ModEq (p^k) j n := by
      change j % p^k = n % p^k
      rw [two,← en2,Nat.mod_eq_of_lt (by omega)]
    exact Or.inl (cancel (dvd_mul_of_dvd_right ((Nat.modEq_iff_dvd' (by omega : j ≤ n)).1 eq) _))

/-- Testing the maximal prime powers of T suffices for its square. -/
private theorem square_dvd_of_local {T B : ℕ} (hT : T ≠ 0) (hB : B ≠ 0)
    (localDiv : ∀ p k : ℕ, p.Prime → 0 < k → p^k ∣ T → (p^k)^2 ∣ B) :
    T^2 ∣ B := by
  apply (Nat.factorization_le_iff_dvd (pow_ne_zero _ hT) hB).mp
  intro p
  rw [Nat.factorization_pow]
  by_cases zero : T.factorization p = 0
  · simp [zero]
  have hp : p.Prime := by
    by_contra np
    exact zero (Nat.factorization_eq_zero_of_not_prime T np)
  have h := localDiv p (T.factorization p) hp (Nat.pos_of_ne_zero zero) (Nat.ordProj_dvd T p)
  have le := (Nat.factorization_le_iff_dvd (pow_ne_zero _ (pow_ne_zero _ hp.ne_zero)) hB).2 h
  simpa [Nat.factorization_pow,hp.factorization] using le p


/-- The first cubic construction produces positive integral m, w and Z,
including at the exceptional power of 3 dividing T. -/
theorem first_cubic_parameters {n j : ℕ} (bad : Bad n 3 j) :
    let s := n.gcd j
    let N := n/s
    let h := j/s
    let T := (n-2)/2
    ∃ m w Z : ℕ, 0 < m ∧ 0 < w ∧ 0 < Z ∧
      m*(n-1) = 3*h*(N-h) ∧ w*T = m*(N-2*h) ∧ Z*T^2 = m^2*(s^2*m-3) := by
  dsimp only
  obtain ⟨m,hmpos,hm⟩ := first_parameter_integral bad
  obtain ⟨four,hj,strict⟩ := cubic_row_reduction bad
  let s := n.gcd j
  let N := n/s
  let h := j/s
  let T := (n-2)/2
  have en : N*s=n := Nat.div_mul_cancel (Nat.gcd_dvd_left n j)
  have ej : h*s=j := Nat.div_mul_cancel (Nat.gcd_dvd_right n j)
  have ed : (N-h)*s=n-j := by rw [Nat.sub_mul,en,ej]
  have prod : m*(s^2*(n-1))=3*j*(n-j) := calc
    _ = (m*(n-1))*s*s := by ring
    _ = (3*h*(N-h))*s*s := by rw [hm]
    _ = 3*(h*s)*((N-h)*s) := by ring
    _ = _ := by rw [ed,ej]
  have algebra : 3*j*(n-j) = 3*(j-1)*(n-j-1)+3*(n-1) := by
    have j1 : j=(j-1)+1 := by omega
    have c1 : n-j=(n-j-1)+1 := by omega
    have n1 : n-1 = (j-1)+(n-j-1)+1 := by omega
    conv_lhs => rw [c1]; lhs; rw [j1]
    rw [n1]; ring
  have full : s^2*m*(n-1) = 3*(j-1)*(n-j-1)+3*(n-1) := by
    rw [← algebra,← prod]; ring
  have jp : 0 < j-1 := by omega
  have cp : 0 < n-j-1 := by omega
  have pos : 0 < 3*(j-1)*(n-j-1) := by positivity
  have gt : 3 < s^2*m := by
    by_contra! le
    have := Nat.mul_le_mul_right (n-1) le
    omega
  have shift : (s^2*m-3)*(n-1) = 3*(j-1)*(n-j-1) := by rw [Nat.sub_mul,full]; omega
  have diff : (N-2*h)*s=n-2*j := by rw [Nat.sub_mul,en,Nat.mul_assoc,ej]
  have nd : 0 < N-2*h := by
    by_contra! hh
    simp only [Nat.eq_zero_of_le_zero hh,Nat.zero_mul] at diff
    omega
  have shiftpos : 0 < s^2*m-3 := by omega
  have tpos : 0 < T := by dsimp [T]; omega
  have twice : T*2 = n-2 := by dsimp [T]; omega
  have td : T ∣ n-2 := ⟨2,twice.symm⟩
  have labels (p k : ℕ) (hp : p.Prime) (hk : 0 < k) (d : p^k ∣ T) :=
    first_local bad hp (by
      have := hp.two_le
      by_contra! sm
      have eq : p=2 := by omega
      subst p
      have even := (dvd_pow_self 2 (Nat.ne_of_gt hk)).trans d
      dsimp [T] at even
      omega) hk (d.trans td) en ej prod shift
  have wdiv : T ∣ m*(N-2*h) := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).2
    intro p k hp d
    by_cases z : k=0
    · simp [z]
    rcases labels p k hp (Nat.pos_of_ne_zero z) d with l|l
    · exact dvd_mul_of_dvd_left l _
    · exact dvd_mul_of_dvd_right l.1 _
  have zpos : 0 < m^2*(s^2*m-3) := Nat.mul_pos (pow_pos hmpos _) shiftpos
  have zdiv : T^2 ∣ m^2*(s^2*m-3) := by
    apply square_dvd_of_local tpos.ne' zpos.ne'
    intro p k hp hk d
    rcases labels p k hp hk d with l|l
    · exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd l 2) _
    · exact dvd_mul_of_dvd_right l.2 _
  obtain ⟨w,hw⟩ := wdiv
  obtain ⟨Z,hZ⟩ := zdiv
  have wp : 0 < m*(N-2*h) := Nat.mul_pos hmpos nd
  refine ⟨m,w,Z,hmpos,?_,?_,hm,by simpa [Nat.mul_comm w] using hw.symm,
    by simpa [Nat.mul_comm Z] using hZ.symm⟩
  · by_contra! h0
    simp [Nat.eq_zero_of_le_zero h0] at hw
    omega
  · by_contra! h0
    simp [Nat.eq_zero_of_le_zero h0] at hZ
    omega


/-- The positive additive triple before primitive normalization. -/
theorem first_additive_parameters {n j : ℕ} (bad : Bad n 3 j) :
    let N := n/(n.gcd j)
    ∃ m w Z : ℕ, 0 < m ∧ 0 < w ∧ 0 < Z ∧
      3*w^2+Z*N^2=4*m^3 ∧
      m*(n-1)=3*(j/(n.gcd j))*(N-j/(n.gcd j)) ∧
      w*((n-2)/2)=m*(N-2*(j/(n.gcd j))) ∧
      Z*((n-2)/2)^2=m^2*((n.gcd j)^2*m-3) := by
  obtain ⟨m,w,Z,hm,hw,hZ,em,ew,ez⟩ := first_cubic_parameters bad
  obtain ⟨four,hi,strict⟩ := cubic_row_reduction bad
  let s := n.gcd j
  let N := n/s
  let h := j/s
  let T := (n-2)/2
  have en : N*s=n := Nat.div_mul_cancel (Nat.gcd_dvd_left n j)
  have ej : h*s=j := Nat.div_mul_cancel (Nat.gcd_dvd_right n j)
  have hs : 0 < s := Nat.gcd_pos_of_pos_right n (by omega)
  have H : 2*h ≤ N := by
    apply Nat.le_of_mul_le_mul_right _ hs
    rw [Nat.mul_assoc,ej,en]; omega
  have Tpos : 0 < T := by dsimp [T]; omega
  have row : 2*T+2 = s*N := by rw [Nat.mul_comm s N,en]; dsimp [T]; omega
  have ypos : 0 < Z*T^2 := Nat.mul_pos hZ (pow_pos Tpos _)
  have G : 3 ≤ s^2*m := by
    by_contra! low
    change Z*T^2=m^2*(s^2*m-3) at ez
    rw [Nat.sub_eq_zero_of_le low.le,Nat.mul_zero] at ez
    omega
  have rowZ : 2*(T:ℤ)+2 = (s:ℤ)*N := by exact_mod_cast row
  have nZ : (s:ℤ)*N = n := by exact_mod_cast (Nat.mul_comm s N).trans en
  have ident := first_cubic_identity (N := (N:ℤ)) (h := (h:ℤ)) (s := (s:ℤ))
    (m := (m:ℤ)) (w := (w:ℤ)) (Z := (Z:ℤ)) (T := (T:ℤ))
    (by exact_mod_cast Tpos.ne') (by omega)
    (by rw [nZ]; change m*(n-1)=3*h*(N-h) at em
        exact_mod_cast (show (m:ℤ)*((n:ℤ)-1)=3*h*((N:ℤ)-h) by
          have lifted := congrArg (fun a : ℕ => (a:ℤ)) em
          push_cast [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : h ≤ N)] at lifted
          exact lifted))
    (by change w*T=m*(N-2*h) at ew
        have lifted := congrArg (fun a : ℕ => (a:ℤ)) ew
        push_cast [Nat.cast_sub H] at lifted
        exact lifted)
    (by change Z*T^2=m^2*(s^2*m-3) at ez
        have lifted := congrArg (fun a : ℕ => (a:ℤ)) ez
        push_cast [Nat.cast_sub G] at lifted
        exact lifted)
  exact ⟨m,w,Z,hm,hw,hZ,by exact_mod_cast ident,em,ew,ez⟩

theorem first_additive_triple {n j : ℕ} (bad : Bad n 3 j) :
    let N := n/(n.gcd j)
    ∃ m w Z : ℕ, 0 < m ∧ 0 < w ∧ 0 < Z ∧ 3*w^2+Z*N^2=4*m^3 := by
  obtain ⟨m,w,Z,hm,hw,hZ,eq,_⟩ := first_additive_parameters bad
  exact ⟨m,w,Z,hm,hw,hZ,eq⟩


/-- Away from 2, the reduced row N may retain just one factor 3. -/
theorem reduced_row_odd_valuation {n j p : ℕ} (bad : Bad n 3 j)
    (hp : p.Prime) (odd : p ≠ 2) :
    (n/(n.gcd j)).factorization p ≤ if p=3 then 1 else 0 := by
  have hi := bad.indices
  have hh := bad.half
  have hn : n ≠ 0 := by omega
  have hj : j ≠ 0 := by omega
  have three : 3 ≤ p := by have := hp.two_le; omega
  rw [Nat.factorization_div (Nat.gcd_dvd_left n j), Nat.factorization_gcd hn hj]
  change n.factorization p - min (n.factorization p) (j.factorization p) ≤ _
  by_cases zero : n.factorization p = 0
  · simp [zero]
  have hk := Nat.pos_of_ne_zero zero
  by_cases ex : p=3 ∧ n.factorization p=1
  · rw [if_pos ex.1,ex.2]; omega
  have active : p ≠ 3 ∨ 2 ≤ n.factorization p := by omega
  have d := Nat.ordProj_dvd n p
  have lab := cubic_label bad (by decide : 0 ≤ 2) hp three hk
    (by simpa using d : p^(n.factorization p) ∣ n-0) active
  have dj := Nat.dvd_of_mod_eq_zero (Nat.eq_zero_of_le_zero lab)
  have ord := (Nat.factorization_le_iff_dvd (pow_ne_zero _ hp.ne_zero) hj).2 dj p
  have le : n.factorization p ≤ j.factorization p := by
    simpa [Nat.factorization_pow,hp.factorization] using ord
  simp [min_eq_left le]

/-- Primitive normalization of the first actual positive additive triple. -/
theorem first_primitive_triple {n j : ℕ} (bad : Bad n 3 j) :
    let N := n/(n.gcd j)
    ∃ m w Z g x y z : ℕ, 0 < m ∧ 0 < w ∧ 0 < Z ∧ 0 < g ∧
      0 < x ∧ 0 < y ∧ x.Coprime y ∧ x+y=z ∧
      x*g=3*w^2 ∧ y*g=Z*N^2 ∧ z*g=4*m^3 := by
  obtain ⟨m,w,Z,hm,hw,hZ,eq⟩ := first_additive_triple bad
  let N := n/(n.gcd j)
  have hi := bad.indices
  have hh := bad.half
  have hn : n ≠ 0 := by omega
  have np : 0 < N := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.gcd_dvd_left n j))
    (Nat.gcd_pos_of_pos_left j (Nat.pos_of_ne_zero hn))
  let a := 3*w^2
  let b := Z*N^2
  let g := a.gcd b
  have ap : 0 < a := by dsimp [a]; positivity
  have bp : 0 < b := by dsimp [b]; positivity
  have gp : 0 < g := Nat.gcd_pos_of_pos_left b ap
  have left : a/g*g=a := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have right : b/g*g=b := Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
  refine ⟨m,w,Z,g,a/g,b/g,a/g+b/g,hm,hw,hZ,gp,
    Nat.div_pos (Nat.le_of_dvd ap (Nat.gcd_dvd_left a b)) gp,
    Nat.div_pos (Nat.le_of_dvd bp (Nat.gcd_dvd_right a b)) gp,
    Nat.coprime_div_gcd_div_gcd gp,rfl,left,right,?_⟩
  rw [Nat.add_mul,left,right]
  exact eq


/-- Manufacture the two positive factors of the second cubic relation.
All subtractions here are in the integers. -/
private theorem second_factors {G u w v n a b : ℤ}
    (hu : 0 < u) (hw : 0 < w) (ha : 0 < a) (hb : 0 < b)
    (hg : 1 < G*w) (hv : v=u+w) (hn : n=G*v+1) (npos : 2 < n)
    (frac : a*v*(n-2)=b*u*(G*w+1)) :
    let C := a*v^2-b*u*w
    let F := 2*b*w-a*v
    0 < C ∧ 0 < F ∧ C*n=b*u^2+2*a*v^2 ∧ C^2+a*v^3*F=b*C*n*w^2 := by
  dsimp only
  have id : (a*v^2-b*u*w)*n=b*u^2+2*a*v^2 := calc
    _ = v*(a*v*(n-2)) + 2*a*v^2-b*u*w*n := by ring
    _ = _ := by rw [frac,hn,hv]; ring
  have pos : 0 < (a*v^2-b*u*w)*n := by rw [id]; positivity
  have cpos : 0 < a*v^2-b*u*w := pos_of_mul_pos_left pos (by omega)
  have fp : (2*b*w-a*v)*(n-2) = b*((u+2*w)*(G*w-1)) := calc
    _ = 2*b*w*(n-2)-a*v*(n-2) := by ring
    _ = _ := by rw [frac,hn,hv]; ring
  have sign : 0 < (2*b*w-a*v)*(n-2) := by
    rw [fp]
    have : 0 < G*w-1 := by omega
    positivity
  refine ⟨cpos,pos_of_mul_pos_left sign (by omega),id,?_⟩
  exact second_cubic_identity (by omega) rfl rfl id

/-- Realize the second construction for either orientation of the columns,
with a/b the reduced fraction j*(n-j)/((n-1)*(n-2)). -/
theorem second_additive_triple {n j : ℕ} (hj : 4 ≤ j) (hc : j+4 ≤ n) :
    let D := n-1
    let G := j.gcd D
    let v := D/G
    let u := j/G
    let w := v-u
    let A := j*(n-j)
    let B := D*(n-2)
    let a := A/(A.gcd B)
    let b := B/(A.gcd B)
    ∃ C F : ℕ, 0 < C ∧ 0 < F ∧ C + b*u*w = a*v^2 ∧ F+a*v=2*b*w ∧
      C*n=b*u^2+2*a*v^2 ∧ C^2+a*v^3*F=b*C*n*w^2 := by
  dsimp only
  let D := n-1
  let G := j.gcd D
  let v := D/G
  let u := j/G
  let w := v-u
  let A := j*(n-j)
  let B := D*(n-2)
  let g := A.gcd B
  let a := A/g
  let b := B/g
  have jp : 0 < j := by omega
  have dp : 0 < D := by dsimp [D]; omega
  have gp : 0 < G := Nat.gcd_pos_of_pos_left D jp
  have dv : G*v=D := Nat.mul_div_cancel' (Nat.gcd_dvd_right j D)
  have ju : G*u=j := Nat.mul_div_cancel' (Nat.gcd_dvd_left j D)
  have gw : G*w=n-j-1 := by dsimp [w]; rw [Nat.mul_sub,dv,ju]; dsimp [D]; omega
  have uv : v=u+w := by
    have le : u ≤ v := Nat.div_le_div_right (by dsimp [D]; omega : j ≤ D)
    dsimp [w]; omega
  have np : n=G*v+1 := by rw [dv]; dsimp [D]; omega
  have cp : n-j=G*w+1 := by rw [gw]; omega
  have up : 0 < u := Nat.div_pos (Nat.le_of_dvd jp (Nat.gcd_dvd_left j D)) gp
  have wp : 0 < w := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at gw; omega
  have Ap : 0 < A := Nat.mul_pos jp (by omega)
  have Bp : 0 < B := Nat.mul_pos dp (by omega)
  have gpos := Nat.gcd_pos_of_pos_left B Ap
  have ap : 0 < a := Nat.div_pos (Nat.le_of_dvd Ap (Nat.gcd_dvd_left A B)) gpos
  have bp : 0 < b := Nat.div_pos (Nat.le_of_dvd Bp (Nat.gcd_dvd_right A B)) gpos
  have ag : a*g=A := Nat.div_mul_cancel (Nat.gcd_dvd_left A B)
  have bg : b*g=B := Nat.div_mul_cancel (Nat.gcd_dvd_right A B)
  have ab : a*B=b*A := by rw [← bg,← ag]; ring
  have frac : a*v*(n-2)=b*u*(G*w+1) := by
    apply Nat.eq_of_mul_eq_mul_left gp
    calc
      _ = a*(D*(n-2)) := by rw [← dv]; ring
      _ = b*(j*(n-j)) := ab
      _ = _ := by rw [cp,← ju]; ring
  have fz : (a:ℤ)*v*((n:ℤ)-2)=(b:ℤ)*u*((G:ℤ)*w+1) := by
    have h := congrArg (fun x : ℕ => (x:ℤ)) frac
    push_cast [Nat.cast_sub (by omega : 2 ≤ n)] at h
    exact h
  have ng : 1 < G*w := by omega
  have h := second_factors (by exact_mod_cast up : 0 < (u:ℤ))
    (by exact_mod_cast wp : 0 < (w:ℤ)) (by exact_mod_cast ap : 0 < (a:ℤ))
    (by exact_mod_cast bp : 0 < (b:ℤ)) (by exact_mod_cast ng)
    (by exact_mod_cast uv) (by exact_mod_cast np) (by exact_mod_cast (by omega : 2 < n)) fz
  let C : ℤ := (a:ℤ)*v^2-(b:ℤ)*u*w
  let F : ℤ := 2*(b:ℤ)*w-(a:ℤ)*v
  change 0 < C ∧ 0 < F ∧ _ at h
  have ec : (C.toNat:ℤ)=C := Int.toNat_of_nonneg h.1.le
  have ef : (F.toNat:ℤ)=F := Int.toNat_of_nonneg h.2.1.le
  refine ⟨C.toNat,F.toNat,by omega,by omega,?_,?_,?_,?_⟩
  · change C.toNat + b*u*w=a*v^2
    zify; push_cast; rw [ec]; dsimp [C]; ring
  · change F.toNat + a*v=2*b*w
    zify; push_cast; rw [ef]; dsimp [F]; ring
  · change C.toNat*n=b*u^2+2*a*v^2
    zify; push_cast; rw [ec]; exact h.2.2.1
  · change C.toNat^2+a*v^3*F.toNat=b*C.toNat*n*w^2
    zify; push_cast; rw [ec,ef]; exact h.2.2.2


/-- Orient the columns by the larger gcd. The bound on v uses the
full divisibility by D, including the exceptional factor 3. -/
private theorem oriented_v_bound {D J c : ℕ} (jp : 0 < J) (Dp : 0 < D)
    (div : D ∣ 3*J*c) (orient : c.gcd D ≤ J.gcd D) :
    (D/(J.gcd D))^2 ≤ 3*D := by
  let G := J.gcd D
  let v := D/G
  let u := J/G
  have gp : 0 < G := Nat.gcd_pos_of_pos_left D jp
  have vg : G*v=D := Nat.mul_div_cancel' (Nat.gcd_dvd_right J D)
  have ug : G*u=J := Nat.mul_div_cancel' (Nat.gcd_dvd_left J D)
  have vu : v.Coprime u := (Nat.coprime_div_gcd_div_gcd gp).symm
  have scaled : G*v ∣ G*((3*c)*u) := by
    rw [vg,show G*(3*c*u) = 3*(G*u)*c by ring,ug]; exact div
  have dc := vu.dvd_of_dvd_mul_right ((Nat.mul_dvd_mul_iff_left gp).1 scaled)
  have vd : v ∣ D := ⟨G,by rw [← vg,Nat.mul_comm]⟩
  have gd := Nat.dvd_gcd dc (dvd_mul_of_dvd_right vd 3)
  rw [Nat.gcd_mul_left] at gd
  have vo : v ≤ 3*G := (Nat.le_of_dvd (Nat.mul_pos (by decide) (Nat.gcd_pos_of_pos_right c Dp)) gd).trans
    (Nat.mul_le_mul_left 3 orient)
  change v^2 ≤ 3*D
  calc
    _ = v*v := pow_two _
    _ ≤ (3*G)*v := Nat.mul_le_mul_right v vo
    _ = _ := by rw [Nat.mul_assoc,vg]

theorem second_orientation {n j : ℕ} (bad : Bad n 3 j) :
    ∃ J c : ℕ, ((J=j ∧ c=n-j) ∨ (J=n-j ∧ c=j)) ∧
      4 ≤ J ∧ 4 ≤ c ∧ J+c=n ∧ ((n-1)/(J.gcd (n-1)))^2 ≤ 3*(n-1) := by
  obtain ⟨_,hi,strict⟩ := cubic_row_reduction bad
  have div := cubic_D_dvd bad (even_row bad)
  rcases le_total ((n-j).gcd (n-1)) (j.gcd (n-1)) with h|h
  · exact ⟨j,n-j,Or.inl ⟨rfl,rfl⟩,hi,by omega,by omega,
      oriented_v_bound (by omega) (by omega) div h⟩
  · exact ⟨n-j,j,Or.inr ⟨rfl,rfl⟩,by omega,hi,by omega,
      oriented_v_bound (by omega) (by omega) (by simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using div) h⟩

/-- Exact primitive normalization: for C² + Y = C*L the primitive
height is L/gcd(C,L). In the paper L is b*n*w². -/
theorem second_normalization {C Y L : ℕ} (cp : 0 < C) (yp : 0 < Y)
    (sum : C^2+Y=C*L) :
    let d := C.gcd L
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x.Coprime y ∧ x+y=L/d ∧
      x*(C*d)=C^2 ∧ y*(C*d)=Y := by
  let g := (C^2).gcd Y
  let d := C.gcd L
  have gp : 0 < g := Nat.gcd_pos_of_pos_right _ yp
  have dp : 0 < d := Nat.gcd_pos_of_pos_left _ cp
  have ge : g = C*d := calc
    _ = (C^2).gcd (C^2+Y) := by simp [g]
    _ = C*d := by rw [sum,pow_two,Nat.gcd_mul_left]
  have left : C^2/g*g=C^2 := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have right : Y/g*g=Y := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have ld : L/d*d=L := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  refine ⟨C^2/g,Y/g,Nat.div_pos (Nat.le_of_dvd (pow_pos cp 2) (Nat.gcd_dvd_left _ _)) gp,
    Nat.div_pos (Nat.le_of_dvd yp (Nat.gcd_dvd_right _ _)) gp,
    Nat.coprime_div_gcd_div_gcd gp,?_,ge ▸ left,ge ▸ right⟩
  apply Nat.eq_of_mul_eq_mul_right gp
  rw [Nat.add_mul,left,right,sum,ge,show L/d*(C*d)=C*(L/d*d) by ring,ld]

set_option maxHeartbeats 1000000 in
open UniqueFactorizationMonoid in
/-- Apply rational abc to the primitive second triple of an actual bad row. -/
theorem second_primitive_abc {n j : ℕ} {K : ℝ} (bad : Bad n 3 j) (abc : RationalABC K) :
    ∃ J : ℕ, (J=j ∨ J=n-j) ∧
    let D := n-1
    let G := J.gcd D
    let v := D/G
    let u := J/G
    let w := v-u
    let A := J*(n-J)
    let B := D*(n-2)
    let a := A/(A.gcd B)
    let b := B/(A.gcd B)
    let L := b*n*w^2
    v^2 ≤ 3*D ∧ ∃ C F x y : ℕ,
      0 < C ∧ 0 < F ∧ C+b*u*w=a*v^2 ∧ F+a*v=2*b*w ∧
      x*(C*(C.gcd L))=C^2 ∧ y*(C*(C.gcd L))=a*v^3*F ∧
      0 < x ∧ 0 < y ∧ x.Coprime y ∧ x+y=L/(C.gcd L) ∧
      ((x+y : ℕ) : ℝ)^9 ≤ K^9 * ((radical (x*y*(x+y)) : ℕ) : ℝ)^10 := by
  obtain ⟨J,c,orient,hJ,hc,hn,hv⟩ := second_orientation bad
  refine ⟨J,orient.imp And.left And.left,hv,?_⟩
  obtain ⟨C,F,cp,fp,ce,fe,_,sum⟩ := second_additive_triple hJ (by omega : J+4 ≤ n)
  let D := n-1
  let G := J.gcd D
  let v := D/G
  let w := v-J/G
  let A := J*(n-J)
  let B := D*(n-2)
  let a := A/(A.gcd B)
  let b := B/(A.gcd B)
  have dp : 0 < D := by dsimp [D]; omega
  have ap : 0 < A := Nat.mul_pos (by omega) (by omega)
  have va : 0 < v := Nat.div_pos (Nat.le_of_dvd dp (Nat.gcd_dvd_right J D))
    (Nat.gcd_pos_of_pos_right J dp)
  have aa : 0 < a := Nat.div_pos (Nat.le_of_dvd ap (Nat.gcd_dvd_left A B))
    (Nat.gcd_pos_of_pos_left B ap)
  change C^2+a*v^3*F=b*C*n*w^2 at sum
  have eq : C^2+a*v^3*F=C*(b*n*w^2) := by rw [sum]; ring
  obtain ⟨x,y,xp,yp,copr,add,left,right⟩ := second_normalization cp (Nat.mul_pos
    (Nat.mul_pos aa (pow_pos va 3)) fp) eq
  exact ⟨C,F,x,y,cp,fp,ce,fe,left,right,xp,yp,copr,add,abc.2 x y _ xp yp copr rfl⟩

/-- The gcd of the row and either column survives reduction of the numerator. -/
theorem column_gcd_dvd_numerator {n J s a b : ℕ} (four : 4 ∣ n) (hn : 4 ≤ n)
    (sn : s ∣ n) (sj : s ∣ J) (eq : a*((n-1)*(n-2))=b*(J*(n-J))) : s ∣ a := by
  let T := (n-2)/2
  obtain ⟨k,hk⟩ := four
  have row : n=2*T+2 := by dsimp [T]; omega
  have st : s.Coprime T := by
    let d := s.gcd T
    have dn : d ∣ n := (Nat.gcd_dvd_left s T).trans sn
    have dt : d ∣ T := Nat.gcd_dvd_right s T
    have d2 : d ∣ 2 := by
      have h := Nat.dvd_sub dn (dvd_mul_of_dvd_right dt 2)
      rwa [row, Nat.add_sub_cancel_left] at h
    have le := Nat.le_of_dvd (by decide : 0 < 2) d2
    change d=1
    by_contra he
    have nz : d ≠ 0 := by intro hz; rw [hz] at d2; norm_num at d2
    have : d=2 := by omega
    rw [this] at dt
    omega
  have sd : s.Coprime (n-1) := (Nat.Coprime.of_dvd_right sn
    ((Nat.coprime_self_sub_left (by omega : 1 ≤ n)).2 (Nat.coprime_one_left n))).symm
  have cop : (s*s).Coprime ((n-1)*T) := by
    simp only [Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right,and_self]
    exact ⟨sd,st⟩
  have div : s*s ∣ (2*a)*((n-1)*T) := by
    rw [show 2*a*((n-1)*T)=a*((n-1)*(n-2)) by
      rw [show n-2=2*T by omega]; ring,eq]
    exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul sj (Nat.dvd_sub sn sj)) b
  have h := cop.dvd_of_dvd_mul_right div
  by_cases even : 2 ∣ s
  · obtain ⟨r,hr⟩ := even
    obtain ⟨q,hq⟩ := h
    have e : s*s*q=2*(s*(r*q)) := by rw [hr]; ring
    exact ⟨r*q,by omega⟩
  · have co := Nat.prime_two.coprime_iff_not_dvd.mpr even
    exact co.symm.dvd_of_dvd_mul_left ((dvd_mul_right s s).trans h)

/-- Height of the second primitive triple after orientation, in integral form. -/
theorem second_primitive_height {n J s a b C : ℕ} (four : 4 ∣ n) (hn : 4 ≤ n)
    (sn : s ∣ n) (sj : s ∣ J) (cp : 0 < C)
    (eq : a*((n-1)*(n-2))=b*(J*(n-J))) :
    let G := J.gcd (n-1)
    let v := (n-1)/G
    let u := J/G
    let w := v-u
    let L := b*n*w^2
    C+b*u*w=a*v^2 → v^2 ≤ 3*(n-1) →
    s ∣ C.gcd L ∧ (L/(C.gcd L))*s ≤ 3*b*n^2 := by
  intro G v u w L ce hv
  have sa := column_gcd_dvd_numerator four hn sn sj eq
  have sd : s.Coprime (n-1) := (Nat.Coprime.of_dvd_right sn
    ((Nat.coprime_self_sub_left (by omega : 1 ≤ n)).2 (Nat.coprime_one_left n))).symm
  have sg := Nat.Coprime.of_dvd_right (Nat.gcd_dvd_right J (n-1)) sd
  have ug : u*G=J := Nat.div_mul_cancel (Nat.gcd_dvd_left J (n-1))
  have su : s ∣ u := sg.dvd_of_dvd_mul_right (by rwa [ug] : s ∣ u*G)
  have sc : s ∣ C := by
    have sum : s ∣ C+b*u*w := ce.symm ▸ dvd_mul_of_dvd_left sa _
    have sub := Nat.dvd_sub sum (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right su b) w)
    simpa using sub
  have sl : s ∣ L := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right sn b) _
  have sdv := Nat.dvd_gcd sc sl
  refine ⟨sdv,?_⟩
  have ww : w^2 ≤ v^2 := Nat.pow_le_pow_left (Nat.sub_le _ _) _
  calc
    _ ≤ (L/(C.gcd L))*(C.gcd L) := Nat.mul_le_mul_left _ (Nat.le_of_dvd
      (Nat.gcd_pos_of_pos_left L cp) sdv)
    _ = L := Nat.div_mul_cancel (Nat.gcd_dvd_right C L)
    _ ≤ b*n*(3*n) := Nat.mul_le_mul_left _ (ww.trans (hv.trans (Nat.mul_le_mul_left 3 (Nat.sub_le _ _))))
    _ = _ := by ring

open UniqueFactorizationMonoid in
/-- The second abc inequality and height bound refer to the same primitive triple. -/
theorem second_abc_height {n j : ℕ} {K : ℝ} (bad : Bad n 3 j) (abc : RationalABC K) :
    let A := j*(n-j)
    let B := (n-1)*(n-2)
    let b := B/(A.gcd B)
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x.Coprime y ∧ (x+y)*(n.gcd j) ≤ 3*b*n^2 ∧
      ((x+y : ℕ) : ℝ)^9 ≤ K^9 * ((radical (x*y*(x+y)) : ℕ) : ℝ)^10 := by
  obtain ⟨J,orient,hv,C,F,x,y,cp,_,ce,_,_,_,xp,yp,copr,add,ineq⟩ := second_primitive_abc bad abc
  obtain ⟨four,hj,hc⟩ := cubic_row_reduction bad
  let A := J*(n-J)
  let B := (n-1)*(n-2)
  let g := A.gcd B
  have ag : A/g*g=A := Nat.div_mul_cancel (Nat.gcd_dvd_left A B)
  have bg : B/g*g=B := Nat.div_mul_cancel (Nat.gcd_dvd_right A B)
  have eq : (A/g)*B=(B/g)*A := by
    calc
      _ = (A/g)*((B/g)*g) := congrArg _ bg.symm
      _ = (B/g)*((A/g)*g) := by ring
      _ = _ := by rw [ag]
  have sj : n.gcd j ∣ J := by
    rcases orient with e|e <;> rw [e]
    · exact Nat.gcd_dvd_right _ _
    · exact Nat.dvd_sub (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have orig : A=j*(n-j) := by
    dsimp [A]
    rcases orient with e|e <;> rw [e]
    rw [show n-(n-j)=j by omega,Nat.mul_comm]
  have h := second_primitive_height four (by omega) (Nat.gcd_dvd_left n j) sj cp eq ce hv
  refine ⟨x,y,xp,yp,copr,?_,ineq⟩
  rw [add]
  have same : J*(n-J)=j*(n-j) := orig
  simpa only [g,A,B,same] using h.2

/-- Size bounds for the original, unnormalized first-triple parameters. -/
theorem first_parameter_sizes {n j m w : ℕ} (bad : Bad n 3 j)
    (em : m*(n-1)=3*(j/(n.gcd j))*(n/(n.gcd j)-j/(n.gcd j)))
    (ew : w*((n-2)/2)=m*(n/(n.gcd j)-2*(j/(n.gcd j)))) (hm : 0 < m) :
    (n.gcd j)^2*m ≤ n ∧ w*(n.gcd j) ≤ 2*m ∧ n ≤ (n/(n.gcd j))^2 := by
  obtain ⟨four,hj,strict⟩ := cubic_row_reduction bad
  let s := n.gcd j
  let N := n/s
  let h := j/s
  let T := (n-2)/2
  have en : N*s=n := Nat.div_mul_cancel (Nat.gcd_dvd_left n j)
  have ej : h*s=j := Nat.div_mul_cancel (Nat.gcd_dvd_right n j)
  have ec : (N-h)*s=n-j := by rw [Nat.sub_mul,en,ej]
  have e : s^2*m*(n-1)=3*j*(n-j) := by
    calc
      _ = s^2*(m*(n-1)) := by ring
      _ = 3*(h*s)*((N-h)*s) := by rw [em]; dsimp [h,N,s]; ring
      _ = _ := by rw [ej,ec]
  have size : s^2*m ≤ n := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < n-1)
    rw [e]
    zify [show j ≤ n by omega,show 1 ≤ n by omega]
    nlinarith [sq_nonneg ((n:ℤ)-2*j),show (4:ℤ) ≤ n by omega]
  have htwo : 2*h ≤ N := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.gcd_pos_of_pos_right n (by omega) : 0 < s)
    rw [Nat.mul_assoc,ej,en]; omega
  have ed : (N-2*h)*s=n-2*j := by rw [Nat.sub_mul,Nat.mul_assoc,ej,en]
  have tpos : 0 < T := by dsimp [T]; omega
  have small : w*s ≤ 2*m := by
    apply Nat.le_of_mul_le_mul_right _ tpos
    calc
      _ = (w*T)*s := by ring
      _ = m*((N-2*h)*s) := by rw [ew]; ring
      _ ≤ m*(2*T) := by rw [ed]; apply Nat.mul_le_mul_left; dsimp [T]; omega
      _ = _ := by ring
  have sq : s*s ≤ N*s := by rw [en]; nlinarith [Nat.mul_le_mul_left (s^2) hm]
  have le := Nat.le_of_mul_le_mul_right sq (Nat.gcd_pos_of_pos_right n (by omega) : 0 < s)
  exact ⟨size,small,en.symm.le.trans ((Nat.mul_le_mul_left N le).trans_eq (pow_two N).symm)⟩

/-- First primitive height in terms of the reduced fraction a/b. -/
theorem first_height_of_parameters {s m w a b T k n : ℕ} (apos : 0 < a)
    (sp : 0 < s) (tp : 0 < T) (cop : a.Coprime b)
    (em : b*(s^2*m)=3*a*(2*T)) (ew : w*T=m*k) (bound : 2*T ≤ n) :
    let g := (4*m^3).gcd (3*w^2)
    a ≤ s^2*(m.gcd w) ∧ (4*m^3/g)*(b^3*s^2) ≤ 108*a*n^3 := by
  intro g
  have ma : a ∣ s^2*m := cop.dvd_of_dvd_mul_left (by rw [em]; exact ⟨3*(2*T),by ring⟩)
  have we : b*(s^2*w)=6*a*k := by
    apply Nat.eq_of_mul_eq_mul_right tp
    calc
      _ = b*(s^2*(w*T)) := by ring
      _ = (b*(s^2*m))*k := by rw [ew]; ring
      _ = _ := by rw [em]; ring
  have wa : a ∣ s^2*w := cop.dvd_of_dvd_mul_left (by rw [we]; exact ⟨6*k,by ring⟩)
  let r := m.gcd w
  have ar := Nat.dvd_gcd ma wa
  rw [Nat.gcd_mul_left] at ar
  have mp : 0 < m := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at em; omega
  have rp : 0 < r := Nat.gcd_pos_of_pos_left w mp
  have al : a ≤ s^2*r := Nat.le_of_dvd (Nat.mul_pos (pow_pos sp _) rp) ar
  refine ⟨al,?_⟩
  have rm : r^2 ∣ m^2 := pow_dvd_pow_of_dvd (Nat.gcd_dvd_left m w) 2
  have rw' : r^2 ∣ w^2 := pow_dvd_pow_of_dvd (Nat.gcd_dvd_right m w) 2
  have rg : r^2 ∣ g := Nat.dvd_gcd (dvd_mul_of_dvd_right
    (rm.trans (pow_dvd_pow m (by decide : 2 ≤ 3))) 4) (dvd_mul_of_dvd_right rw' 3)
  have gp : 0 < g := Nat.gcd_pos_of_pos_left _ (by positivity)
  have ag : a^2 ≤ s^4*g := calc
    _ ≤ (s^2*r)^2 := Nat.pow_le_pow_left al _
    _ = s^4*r^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_of_dvd gp rg)
  let H := 4*m^3/g
  have hge : H*g=4*m^3 := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have mb : b*(s^2*m) ≤ 3*a*n := em.le.trans (Nat.mul_le_mul_left _ bound)
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (pow_pos apos 2) (pow_pos sp 4))
  calc
    _ = H*b^3*s^6*a^2 := by dsimp [H]; ring
    _ ≤ H*b^3*s^6*(s^4*g) := Nat.mul_le_mul_left _ ag
    _ = 4*(b*(s^2*m))^3*s^4 := by
      calc
        _ = (H*g)*(b^3*s^10) := by ring
        _ = _ := by rw [hge]; ring
    _ ≤ 4*(3*a*n)^3*s^4 := by gcongr
    _ = _ := by ring

/-- The reduced numerator and denominator bound the first height on a bad row. -/
theorem first_height_on_row {n j m w : ℕ} (bad : Bad n 3 j) :
    let s := n.gcd j
    let A := j*(n-j)
    let B := (n-1)*(n-2)
    let a := A/(A.gcd B)
    let b := B/(A.gcd B)
    let T := (n-2)/2
    m*(n-1)=3*(j/s)*(n/s-j/s) → w*T=m*(n/s-2*(j/s)) →
    b*(s^2*m)=3*a*(2*T) ∧ a ≤ s^2*(m.gcd w) ∧
      (4*m^3/((4*m^3).gcd (3*w^2)))*(b^3*s^2) ≤ 108*a*n^3 := by
  intro s A B a b T em ew
  obtain ⟨four,hj,strict⟩ := cubic_row_reduction bad
  have sp : 0 < s := Nat.gcd_pos_of_pos_right n (by omega)
  have ap : 0 < A := Nat.mul_pos (by omega) (by omega)
  have gp := Nat.gcd_pos_of_pos_left B ap
  have apos : 0 < a := Nat.div_pos (Nat.le_of_dvd ap (Nat.gcd_dvd_left A B)) gp
  have ag : a*(A.gcd B)=A := Nat.div_mul_cancel (Nat.gcd_dvd_left A B)
  have bg : b*(A.gcd B)=B := Nat.div_mul_cancel (Nat.gcd_dvd_right A B)
  have eq : a*B=b*A := by
    calc
      _ = a*(b*(A.gcd B)) := congrArg _ bg.symm
      _ = b*(a*(A.gcd B)) := by ring
      _ = _ := by rw [ag]
  have en : n/s*s=n := Nat.div_mul_cancel (Nat.gcd_dvd_left n j)
  have ej : j/s*s=j := Nat.div_mul_cancel (Nat.gcd_dvd_right n j)
  have ec : (n/s-j/s)*s=n-j := by rw [Nat.sub_mul,en,ej]
  have frac : b*(s^2*m)=3*a*(2*T) := by
    apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < n-1)
    calc
      _ = b*s^2*(m*(n-1)) := by ring
      _ = 3*(b*((j/s*s)*((n/s-j/s)*s))) := by rw [em]; ring
      _ = 3*(a*B) := by rw [ej,ec,eq]
      _ = _ := by dsimp [B]; rw [show n-2=2*T by dsimp [T]; omega]; ring
  exact ⟨frac,first_height_of_parameters apos sp (by dsimp [T]; omega)
    (Nat.coprime_div_gcd_div_gcd gp) frac ew (by dsimp [T]; omega)⟩

/-- The reduced row is even, and the first cubic parameter is odd. -/
theorem first_parameter_parity {n j m w : ℕ} (bad : Bad n 3 j) (mp : 0 < m)
    (em : m*(n-1)=3*(j/(n.gcd j))*(n/(n.gcd j)-j/(n.gcd j)))
    (ew : w*((n-2)/2)=m*(n/(n.gcd j)-2*(j/(n.gcd j)))) :
    2 ∣ n/(n.gcd j) ∧ ¬2 ∣ m := by
  obtain ⟨four,hj,strict⟩ := cubic_row_reduction bad
  let s := n.gcd j
  let N := n/s
  let h := j/s
  have sp : 0 < s := Nat.gcd_pos_of_pos_right n (by omega)
  have en : N*s=n := Nat.div_mul_cancel (Nat.gcd_dvd_left n j)
  have ej : h*s=j := Nat.div_mul_cancel (Nat.gcd_dvd_right n j)
  have size : n ≤ N^2 := (first_parameter_sizes bad em ew mp).2.2
  have np : 0 < N := by by_contra! e; simp [Nat.eq_zero_of_le_zero e] at en; omega
  have even : 2 ∣ N := by
    by_contra odd
    have divides : N ∣ 3 := by
      apply (Nat.factorization_le_iff_dvd np.ne' (by decide : 3 ≠ 0)).mp
      intro p
      by_cases hp : p.Prime
      · by_cases two : p=2
        · subst p; rw [Nat.factorization_eq_zero_of_not_dvd odd]; exact Nat.zero_le _
        · have bnd := reduced_row_odd_valuation bad hp two
          by_cases three : p=3
          · subst p; simpa [Nat.prime_three.factorization] using bnd
          · exact (by simpa [N,s,three] using bnd : N.factorization p ≤ 0).trans (Nat.zero_le _)
      · rw [Nat.factorization_eq_zero_of_not_prime N hp]; exact Nat.zero_le _
    have le := Nat.le_of_dvd (by decide : 0 < 3) divides
    interval_cases N <;> norm_num at * <;> omega
  have cop : N.Coprime h := Nat.coprime_div_gcd_div_gcd sp
  have oddh : ¬2 ∣ h := (Nat.prime_two.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left even cop))
  have le : h ≤ N := Nat.div_le_div_right (by omega : j ≤ n)
  have oddrest : ¬2 ∣ N-h := by omega
  refine ⟨even,?_⟩
  intro dm
  have div := dvd_mul_of_dvd_left dm (n-1)
  rw [em] at div
  rcases Nat.prime_two.dvd_mul.mp div with d|d
  · rcases Nat.prime_two.dvd_mul.mp d with d|d
    · norm_num at d
    · exact oddh d
  · exact oddrest d

/-- At most a factor 36 from the squared reduced row can enter the gcd. -/
theorem first_common_row_factor {n j m g : ℕ} (bad : Bad n 3 j) (mp : 0 < m)
    (odd : ¬2 ∣ m) (gd : g ∣ 4*m^3) :
    g.gcd ((n/(n.gcd j))^2) ∣ 36 := by
  let N := n/(n.gcd j)
  have hi := bad.indices
  have hh := bad.half
  have np : 0 < N := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left n j))
    (Nat.gcd_pos_of_pos_right n (by omega))
  let d := g.gcd (N^2)
  have dp : 0 < d := Nat.gcd_pos_of_pos_right _ (pow_pos np _)
  apply (Nat.factorization_le_iff_dvd dp.ne' (by decide : 36 ≠ 0)).mp
  intro p
  by_cases hp : p.Prime
  · by_cases two : p=2
    · subst p
      have h := (Nat.factorization_le_iff_dvd dp.ne' (by positivity : 4*m^3 ≠ 0)).2
        ((Nat.gcd_dvd_left _ _).trans gd) 2
      have dl := (Nat.factorization_le_iff_dvd (by decide : 4 ≠ 0) (by decide : 36 ≠ 0)).2
        (by decide : 4 ∣ 36) 2
      apply LE.le.trans _ dl
      simpa [Nat.factorization_mul (by decide : 4 ≠ 0) (pow_ne_zero 3 mp.ne'),
        Nat.factorization_pow,Nat.factorization_eq_zero_of_not_dvd odd] using h
    · have h := (Nat.factorization_le_iff_dvd dp.ne' (pow_ne_zero 2 np.ne')).2
        (Nat.gcd_dvd_right g (N^2)) p
      have hn := reduced_row_odd_valuation bad hp two
      change N.factorization p ≤ _ at hn
      simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at h
      by_cases three : p=3
      · subst p
        have dl := (Nat.factorization_le_iff_dvd (by decide : 3^2 ≠ 0) (by decide : 36 ≠ 0)).2
          (by decide : 3^2 ∣ 36) 3
        change (3^2 : ℕ).factorization 3 ≤ (36 : ℕ).factorization 3 at dl
        rw [Nat.factorization_pow] at dl
        simp [Nat.prime_three.factorization] at dl
        simp at hn
        omega
      · simp [three] at hn
        simp [hn] at h
        exact h.trans_le (Nat.zero_le _)
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; exact Nat.zero_le _

/-- For the first triple, cancelling the common factor with Z leaves a
denominator dividing 36, including both exceptional primes. -/
theorem first_cancelled_factor {n j m g Z y : ℕ} (bad : Bad n 3 j)
    (mp : 0 < m) (odd : ¬2 ∣ m) (gp : 0 < g) (gd : g ∣ 4*m^3)
    (eq : y*g=Z*(n/(n.gcd j))^2) :
    let t := g.gcd Z
    g/t ∣ 36 ∧ y*(g/t)=(Z/t)*(n/(n.gcd j))^2 := by
  intro t
  have tp : 0 < t := Nat.gcd_pos_of_pos_left Z gp
  have gt : g/t*t=g := Nat.div_mul_cancel (Nat.gcd_dvd_left g Z)
  have zt : Z/t*t=Z := Nat.div_mul_cancel (Nat.gcd_dvd_right g Z)
  have e : y*(g/t)=(Z/t)*(n/(n.gcd j))^2 := by
    apply Nat.eq_of_mul_eq_mul_right tp
    calc
      _ = y*g := by rw [Nat.mul_assoc,gt]
      _ = _ := eq
      _ = _ := by conv_lhs => rw [← zt]
                  ring
  have co : (g/t).Coprime (Z/t) := Nat.coprime_div_gcd_div_gcd tp
  have dv := co.dvd_of_dvd_mul_left (e ▸ dvd_mul_left (g/t) y)
  exact ⟨(Nat.dvd_gcd ⟨t,gt.symm⟩ dv).trans (first_common_row_factor bad mp odd gd),e⟩

open UniqueFactorizationMonoid in
/-- Radical estimate for the first primitive triple, with denominators cleared. -/
theorem first_radical_bound {n j m w Z g x y z : ℕ} (bad : Bad n 3 j)
    (mp : 0 < m) (wp : 0 < w) (zp : 0 < Z) (gp : 0 < g) (odd : ¬2 ∣ m)
    (ex : x*g=3*w^2) (ey : y*g=Z*(n/(n.gcd j))^2) (ez : z*g=4*m^3) :
    radical (x*y*z)*(m.gcd w)*g ≤ 216*m*w*Z := by
  let N := n/(n.gcd j)
  let t := g.gcd Z
  let q := Z/t
  have gd : g ∣ 4*m^3 := ez ▸ dvd_mul_left g z
  obtain ⟨dv,ye⟩ := first_cancelled_factor bad mp odd gp gd ey
  have tp : 0 < t := Nat.gcd_pos_of_pos_left Z gp
  have qp : 0 < q := Nat.div_pos (Nat.le_of_dvd zp (Nat.gcd_dvd_right g Z)) tp
  have lp := Nat.lcm_pos mp wp
  have pos : 0 < 6*(m.lcm w)*q := by positivity
  have rad : radical (x*y*z) ∣ 6*(m.lcm w)*q := by
    apply (Nat.radical_dvd_iff pos.ne').2
    intro p mem
    obtain ⟨hp,pd,_⟩ := Nat.mem_primeFactors.mp mem
    apply Nat.mem_primeFactors.mpr
    refine ⟨hp,?_,pos.ne'⟩
    by_cases small : p=2 ∨ p=3
    · have d6 : p ∣ 6 := by rcases small with rfl|rfl <;> decide
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left d6 _) _
    have p2 : p ≠ 2 := fun e => small (Or.inl e)
    have p3 : p ≠ 3 := fun e => small (Or.inr e)
    have nd : ¬p ∣ N := by
      intro h
      have v := reduced_row_odd_valuation bad hp p2
      have np := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left n j) (by have := bad.indices; have := bad.half; omega)
      have hn : 0 < N := Nat.div_pos (Nat.le_of_dvd (by have := bad.indices; have := bad.half; omega)
        (Nat.gcd_dvd_left n j)) np
      have positive := hp.factorization_pos_of_dvd hn.ne' h
      change N.factorization p ≤ _ at v
      simp [p3] at v
      omega
    have lcm_dvd (h : p ∣ m ∨ p ∣ w) : p ∣ 6*(m.lcm w)*q := by
      have d : p ∣ m.lcm w := h.elim (fun e => e.trans (Nat.dvd_lcm_left _ _))
        (fun e => e.trans (Nat.dvd_lcm_right _ _))
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right d _) _
    rcases hp.dvd_mul.mp pd with pxy|pz
    · rcases hp.dvd_mul.mp pxy with px|py
      · have d := dvd_mul_of_dvd_left px g
        rw [ex] at d
        rcases hp.dvd_mul.mp d with d|d
        · exact (p3 ((Nat.dvd_prime Nat.prime_three).mp d |>.resolve_left hp.ne_one)).elim
        · exact lcm_dvd (.inr (hp.dvd_of_dvd_pow d))
      · have d := dvd_mul_of_dvd_left py (g/t)
        rw [ye] at d
        rcases hp.dvd_mul.mp d with d|d
        · exact dvd_mul_of_dvd_right d _
        · exact (nd (hp.dvd_of_dvd_pow d)).elim
    · have d := dvd_mul_of_dvd_left pz g
      rw [ez] at d
      rcases hp.dvd_mul.mp d with d|d
      · have dt := hp.dvd_of_dvd_pow (show p ∣ 2^2 from d)
        exact (p2 ((Nat.dvd_prime Nat.prime_two).mp dt |>.resolve_left hp.ne_one)).elim
      · exact lcm_dvd (.inl (hp.dvd_of_dvd_pow d))
  have qt : q*t=Z := Nat.div_mul_cancel (Nat.gcd_dvd_right g Z)
  have gt : g/t*t=g := Nat.div_mul_cancel (Nat.gcd_dvd_left g Z)
  have cap : g ≤ 36*t := gt.symm.le.trans (Nat.mul_le_mul_right t (Nat.le_of_dvd (by decide) dv))
  calc
    _ ≤ 6*(m.lcm w)*q*(m.gcd w)*(36*t) := by
      gcongr
      exact Nat.le_of_dvd pos rad
    _ = 216*((m.gcd w)*(m.lcm w))*(q*t) := by ring
    _ = _ := by rw [Nat.gcd_mul_lcm,qt]; ring

/-- Cancellation at D=n-1 leaves at most the inactive factor 3 in the denominator. -/
theorem second_denominator_at_D {n J a b : ℕ} (hn : 4 ≤ n) (cop : a.Coprime b)
    (div : n-1 ∣ 3*(J*(n-J))) (eq : a*((n-1)*(n-2))=b*(J*(n-J))) :
    b ∣ 3*(n-2) ∧ b.gcd (n-1) ∣ 3 := by
  obtain ⟨k,hk⟩ := div
  have e : a*(3*(n-2))=b*k := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < n-1)
    calc
      _ = 3*(a*((n-1)*(n-2))) := by ring
      _ = b*(3*(J*(n-J))) := by rw [eq]; ring
      _ = _ := by rw [hk]; ring
  have db := cop.symm.dvd_of_dvd_mul_left (e.symm ▸ dvd_mul_right b k)
  refine ⟨db,?_⟩
  have cc : (n-1).Coprime (n-2) := by
    rw [show n-1=(n-2)+1 by omega]
    exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
  exact (Nat.Coprime.of_dvd_left (Nat.gcd_dvd_right b (n-1)) cc).dvd_of_dvd_mul_right
    ((Nat.gcd_dvd_left _ _).trans db)

/-- Bound Z/m after clearing the denominator b²s². -/
theorem first_Z_estimate {m s Z T a b : ℕ} (sp : 0 < s) (tp : 0 < T)
    (ez : Z*T^2=m^2*(s^2*m-3)) (em : b*(s^2*m)=3*a*(2*T)) :
    Z*b^2*s^2 ≤ 36*m*a^2 := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (pow_pos sp 2) (pow_pos tp 2))
  calc
    _ = (Z*T^2)*(b^2*s^4) := by ring
    _ ≤ (m^2*(s^2*m))*(b^2*s^4) := by rw [ez]; gcongr; exact Nat.sub_le _ _
    _ = m*s^2*(b*(s^2*m))^2 := by ring
    _ = _ := by rw [em]; ring

/-- First height-to-radical ratio in the integral form R*b²*s ≤ 3888*a*H. -/
theorem first_ratio_of_estimates {R H m w Z s g r a b : ℕ}
    (ap : 0 < a) (sp : 0 < s) (gp : 0 < g)
    (rad : R*r*g ≤ 216*m*w*Z) (width : w*s ≤ 2*m)
    (num : a ≤ s^2*r) (zbound : Z*b^2*s^2 ≤ 36*m*a^2) (height : H*g=4*m^3) :
    R*b^2*s ≤ 3888*a*H := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.mul_pos ap gp) (pow_pos sp 2))
  calc
    _ = R*b^2*s*g*s^2*a := by ring
    _ ≤ R*b^2*s*g*s^2*(s^2*r) := Nat.mul_le_mul_left _ num
    _ = (R*r*g)*(b^2*s^5) := by ring
    _ ≤ (216*m*w*Z)*(b^2*s^5) := Nat.mul_le_mul_right _ rad
    _ = 216*m*s^2*(w*s)*(Z*b^2*s^2) := by ring
    _ ≤ 216*m*s^2*(2*m)*(36*m*a^2) := by gcongr
    _ = 3888*a*(4*m^3)*(a*s^2) := by ring
    _ = _ := by rw [← height]; ring

open UniqueFactorizationMonoid in
/-- Both estimates and abc for the same first primitive triple on a bad row. -/
theorem first_abc_estimates {n j : ℕ} {K : ℝ} (bad : Bad n 3 j) (abc : RationalABC K) :
    let s := n.gcd j
    let A := j*(n-j)
    let B := (n-1)*(n-2)
    let a := A/(A.gcd B)
    let b := B/(A.gcd B)
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x.Coprime y ∧
      let H := x+y
      let R := radical (x*y*H)
      H*(b^3*s^2) ≤ 108*a*n^3 ∧ R*b^2*s ≤ 3888*a*H ∧
        (H:ℝ)^9 ≤ K^9*(R:ℝ)^10 := by
  intro s A B a b
  obtain ⟨m,w,Z,mp,wp,zp,sum,em,ew,ez⟩ := first_additive_parameters bad
  obtain ⟨frac,num,hb⟩ := first_height_on_row bad em ew
  obtain ⟨_,odd⟩ := first_parameter_parity bad mp em ew
  obtain ⟨_,width,_⟩ := first_parameter_sizes bad em ew mp
  obtain ⟨_,hj,strict⟩ := cubic_row_reduction bad
  have sp : 0 < s := Nat.gcd_pos_of_pos_right n (by omega)
  have apos : 0 < A := Nat.mul_pos (by omega) (by omega)
  have ap : 0 < a := Nat.div_pos (Nat.le_of_dvd apos (Nat.gcd_dvd_left A B))
    (Nat.gcd_pos_of_pos_left B apos)
  have zb := first_Z_estimate sp (by omega : 0 < (n-2)/2) ez frac
  let W := 3*w^2
  let V := Z*(n/s)^2
  let g := W.gcd V
  let x := W/g
  let y := V/g
  have np : 0 < n/s := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left n j)) sp
  have Wp : 0 < W := by dsimp [W]; positivity
  have Vp : 0 < V := Nat.mul_pos zp (pow_pos np _)
  have gp : 0 < g := Nat.gcd_pos_of_pos_left V Wp
  have xp : 0 < x := Nat.div_pos (Nat.le_of_dvd Wp (Nat.gcd_dvd_left W V)) gp
  have yp : 0 < y := Nat.div_pos (Nat.le_of_dvd Vp (Nat.gcd_dvd_right W V)) gp
  have co : x.Coprime y := Nat.coprime_div_gcd_div_gcd gp
  have ex : x*g=W := Nat.div_mul_cancel (Nat.gcd_dvd_left W V)
  have ey : y*g=V := Nat.div_mul_cancel (Nat.gcd_dvd_right W V)
  have he : (x+y)*g=4*m^3 := by rw [Nat.add_mul,ex,ey]; exact sum
  have ge : (4*m^3).gcd W=g := by rw [← sum,Nat.gcd_comm]; simp [W,V,g,s]
  have hdiv : 4*m^3/g=x+y := by rw [← he,Nat.mul_div_cancel _ gp]
  change (4*m^3/((4*m^3).gcd W))*(b^3*s^2) ≤ 108*a*n^3 at hb
  rw [ge,hdiv] at hb
  have rb := first_radical_bound bad mp wp zp gp odd ex ey he
  exact ⟨x,y,xp,yp,co,hb,first_ratio_of_estimates ap sp gp rb width num zb he,
    abc.2 x y _ xp yp co rfl⟩

/-- The common factor of C and v² is supported by the exceptional factor 3. -/
theorem second_common_square {C a b u v w S : ℕ} (ce : C+b*u*w=a*v^2)
    (vu : v.Coprime u) (vw : v.Coprime w) (vs : v.Coprime S)
    (den : b ∣ 3*S) : C.gcd (v^2) ∣ 3 := by
  let d := C.gcd (v^2)
  have dv : d ∣ v^2 := Nat.gcd_dvd_right _ _
  have cu : d.Coprime u := Nat.Coprime.of_dvd_left dv (vu.pow_left 2)
  have cw : d.Coprime w := Nat.Coprime.of_dvd_left dv (vw.pow_left 2)
  have cs : d.Coprime S := Nat.Coprime.of_dvd_left dv (vs.pow_left 2)
  have dsum : d ∣ C+b*u*w := ce.symm ▸ dvd_mul_of_dvd_right dv a
  have rhs : d ∣ b*u*w := by
    simpa using Nat.dvd_sub dsum (Nat.gcd_dvd_left C (v^2))
  exact cs.dvd_of_dvd_mul_right ((cu.dvd_of_dvd_mul_right (cw.dvd_of_dvd_mul_right rhs)).trans den)

/-- Controlling gcd(C,v²) by a squarefree 3 controls gcd(C*d,v³) by 9. -/
theorem second_common_cube {C d v : ℕ} (cp : 0 < C) (dp : 0 < d) (vp : 0 < v)
    (dc : d ∣ C) (square : C.gcd (v^2) ∣ 3) : (C*d).gcd (v^3) ∣ 9 := by
  have hpos := Nat.gcd_pos_of_pos_left (v^3) (Nat.mul_pos cp dp)
  apply (Nat.factorization_le_iff_dvd hpos.ne' (by decide : 9 ≠ 0)).mp
  intro p
  have h := (Nat.factorization_le_iff_dvd (Nat.gcd_pos_of_pos_left (v^2) cp).ne'
    (by decide : 3 ≠ 0)).2 square p
  have dle := (Nat.factorization_le_iff_dvd dp.ne' cp.ne').2 dc p
  simp only [Nat.factorization_gcd cp.ne' (pow_ne_zero 2 vp.ne'),Finsupp.inf_apply,
    Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at h
  rw [Nat.factorization_gcd (Nat.mul_pos cp dp).ne' (pow_ne_zero 3 vp.ne'),Finsupp.inf_apply,
    Nat.factorization_mul cp.ne' dp.ne',Finsupp.add_apply,Nat.factorization_pow,
    Finsupp.smul_apply,smul_eq_mul]
  change _ ≤ (3^2 : ℕ).factorization p
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  by_cases e : p=3
  · subst p; simp [Nat.prime_three.factorization] at h ⊢; omega
  · have zero : (3:ℕ).factorization p=0 := by simp [Nat.prime_three.factorization,Ne.symm e]
    rw [zero] at h ⊢
    omega

/-- Every denominator prime above three forces the middle label in both columns. -/
theorem denominator_middle_label {n j p : ℕ} (bad : Bad n 3 j) (hp : p.Prime)
    (large : 3 < p) :
    let A := j*(n-j)
    let B := (n-1)*(n-2)
    p ∣ B/(A.gcd B) → p ∣ j-1 ∧ p ∣ n-j-1 := by
  intro A B pb
  obtain ⟨_,hj,strict⟩ := cubic_row_reduction bad
  have Ap : 0 < A := Nat.mul_pos (by omega) (by omega)
  have Bp : 0 < B := Nat.mul_pos (by omega) (by omega)
  let b := B/(A.gcd B)
  have bp : 0 < b := Nat.div_pos (Nat.le_of_dvd Bp (Nat.gcd_dvd_right A B))
    (Nat.gcd_pos_of_pos_left B Ap)
  have h := hp.factorization_pos_of_dvd bp.ne' pb
  dsimp [b] at h
  rw [Nat.factorization_div (Nat.gcd_dvd_right A B),Nat.factorization_gcd Ap.ne' Bp.ne'] at h
  change 0 < B.factorization p - min (A.factorization p) (B.factorization p) at h
  have gt : A.factorization p < B.factorization p := by omega
  have div := cubic_D_dvd bad (even_row bad)
  have Ddiv : n-1 ∣ 3*A := by simpa [A,Nat.mul_assoc] using div
  have fd := (Nat.factorization_le_iff_dvd (by omega : n-1 ≠ 0)
    (Nat.mul_pos (by decide : 0 < 3) Ap).ne').2 Ddiv p
  have not3 : ¬p ∣ 3 := fun e => (Nat.not_le.mpr large) (Nat.le_of_dvd (by decide) e)
  simp [Nat.factorization_mul (by decide : 3 ≠ 0) Ap.ne',Nat.factorization_eq_zero_of_not_dvd not3] at fd
  simp only [B,Nat.factorization_mul (by omega : n-1 ≠ 0) (by omega : n-2 ≠ 0),Finsupp.add_apply] at gt
  let k := (n-2).factorization p
  have kp : 0 < k := by dsimp [k]; omega
  have qS : p^k ∣ n-2 := Nat.ordProj_dvd _ _
  have pq : p ∣ p^k := dvd_pow_self _ kp.ne'
  have nd : ¬p ∣ n-1 := by
    intro d
    have e := Nat.dvd_sub d (pq.trans qS)
    rw [show n-1-(n-2)=1 by omega] at e
    exact hp.not_dvd_one e
  rw [Nat.factorization_eq_zero_of_not_dvd nd,zero_add] at gt
  have no : ¬p^k ∣ A := by
    intro d
    have f := (Nat.factorization_le_iff_dvd (pow_ne_zero _ hp.ne_zero) Ap.ne').2 d p
    simpa [Nat.factorization_pow,hp.factorization,k,not_le.mpr gt] using f
  have lab := cubic_label bad (by decide : 2 ≤ 2) hp (by omega) kp qS (by omega)
  have modn : Nat.ModEq (p^k) 2 n := (Nat.modEq_iff_dvd' (by omega)).2 qS
  have lo : 2 < p^k := lt_of_lt_of_le (by omega : 2 < p) (Nat.le_of_dvd (pow_pos hp.pos _) pq)
  have nz : j%p^k ≠ 0 := fun e => no (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero e) _)
  have nt : j%p^k ≠ 2 := by
    intro e
    have m : Nat.ModEq (p^k) j n := by change j%p^k=n%p^k; rw [e,← modn,Nat.mod_eq_of_lt lo]
    exact no (dvd_mul_of_dvd_right ((Nat.modEq_iff_dvd' (by omega)).1 m) _)
  have jres : j%p^k=1 := by
    generalize j%p^k = r at lab nz nt ⊢
    omega
  have one : Nat.ModEq (p^k) 1 j := by
    change 1%p^k=j%p^k
    rw [jres,Nat.mod_eq_of_lt (by omega : 1 < p^k)]
  have mc : Nat.ModEq (p^k) (j+1) n := (one.symm.add_right 1).trans modn
  exact ⟨pq.trans ((Nat.modEq_iff_dvd' (by omega)).1 one),
    pq.trans (by simpa only [Nat.sub_sub] using (Nat.modEq_iff_dvd' (by omega)).1 mc)⟩

open UniqueFactorizationMonoid in
/-- Prime support of the second height before primitive normalization. -/
theorem second_height_radical {n j J : ℕ} (bad : Bad n 3 j) (orient : J=j ∨ J=n-j) :
    let s := n.gcd j
    let A := j*(n-j)
    let B := (n-1)*(n-2)
    let b := B/(A.gcd B)
    let G := J.gcd (n-1)
    let w := (n-1)/G-J/G
    radical (b*n*w) ∣ 6*s*w := by
  intro s A B b G w
  obtain ⟨_,hj,strict⟩ := cubic_row_reduction bad
  have jpos : 4 ≤ J := by rcases orient with e|e <;> omega
  have cpos : J+4 ≤ n := by rcases orient with e|e <;> omega
  have gw : G*w=n-J-1 := by
    dsimp [w]; rw [Nat.mul_sub,Nat.mul_div_cancel' (Nat.gcd_dvd_right J (n-1)),
      Nat.mul_div_cancel' (Nat.gcd_dvd_left J (n-1))]; omega
  have wp : 0 < w := by by_contra! z; simp [Nat.eq_zero_of_le_zero z] at gw; omega
  have sp : 0 < s := Nat.gcd_pos_of_pos_right n (by omega)
  have positive : 0 < 6*s*w := by positivity
  apply (Nat.radical_dvd_iff positive.ne').2
  intro p mem
  obtain ⟨hp,pd,_⟩ := Nat.mem_primeFactors.mp mem
  refine Nat.mem_primeFactors.mpr ⟨hp,?_,positive.ne'⟩
  by_cases large : 3 < p
  · rcases hp.dvd_mul.mp pd with prod|dw
    · rcases hp.dvd_mul.mp prod with db|dn
      · obtain ⟨left,right⟩ := denominator_middle_label bad hp large db
        have jl : p ∣ J-1 ∧ p ∣ n-J-1 := by
          rcases orient with e|e <;> rw [e]
          · exact ⟨left,right⟩
          · rw [show n-(n-j)=j by omega]; exact ⟨right,left⟩
        have notG : ¬p ∣ G := by
          intro pg
          have one := Nat.dvd_sub (pg.trans (Nat.gcd_dvd_left J (n-1))) jl.1
          rw [show J-(J-1)=1 by omega] at one
          exact hp.not_dvd_one one
        exact dvd_mul_of_dvd_right ((hp.dvd_mul.mp (gw.symm ▸ jl.2)).resolve_left notG) _
      · have en : n/s*s=n := Nat.div_mul_cancel (Nat.gcd_dvd_left n j)
        rcases hp.dvd_mul.mp (en.symm ▸ dn) with d|d
        · have v := reduced_row_odd_valuation bad hp (by omega)
          have np : 0 < n/s := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left n j)) sp
          have f := hp.factorization_pos_of_dvd np.ne' d
          change 0 < (n/(n.gcd j)).factorization p at f
          simp [show p ≠ 3 by omega] at v
          omega
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right d 6) _
    · exact dvd_mul_of_dvd_right dw _
  · have low := hp.two_le
    have d6 : p ∣ 6 := by interval_cases p <;> decide
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left d6 _) _

open UniqueFactorizationMonoid in
/-- The normalized second triple satisfies the radical estimate with constant 54. -/
theorem second_radical_bound {C d a b v n s w F x y H : ℕ}
    (cp : 0 < C) (dp : 0 < d) (vp : 0 < v) (wp : 0 < w) (bp : 0 < b) (np : 0 < n)
    (sp : 0 < s) (yp : 0 < y) (ex : x*(C*d)=C^2) (ey : y*(C*d)=a*v^3*F)
    (eh : H*d=b*n*w^2) (cube : (C*d).gcd (v^3) ∣ 9)
    (support : radical (b*n*w) ∣ 6*s*w) :
    radical (x*y*H)*d^2 ≤ 54*v*a*s*w*F := by
  let g := C*d
  let t := g.gcd (v^3)
  have gp : 0 < g := Nat.mul_pos cp dp
  have tp : 0 < t := Nat.gcd_pos_of_pos_left _ gp
  have gt : g/t*t=g := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have vt : v^3/t*t=v^3 := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have e : y*(g/t)=(a*F)*(v^3/t) := by
    apply Nat.eq_of_mul_eq_mul_right tp
    rw [Nat.mul_assoc,gt,Nat.mul_assoc,vt]; change y*(C*d)=_; rw [ey]; ring
  have cop : (g/t).Coprime (v^3/t) := Nat.coprime_div_gcd_div_gcd tp
  obtain ⟨k,hk⟩ := cop.dvd_of_dvd_mul_right (e ▸ dvd_mul_left (g/t) y)
  have gtp : 0 < g/t := Nat.div_pos (Nat.le_of_dvd gp (Nat.gcd_dvd_left _ _)) tp
  have yk : y=k*(v^3/t) := by
    apply Nat.eq_of_mul_eq_mul_right gtp
    rw [e,hk]; ring
  have kp : 0 < k := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at yk; omega
  have ry : radical y ∣ k*v := by
    rw [yk]
    exact radical_mul_dvd.trans (mul_dvd_mul radical_dvd_self
      ((radical_dvd_radical (show v^3/t ∣ v^3 from ⟨t,vt.symm⟩) (pow_ne_zero _ vp.ne')).trans
        (radical_pow_dvd.trans radical_dvd_self)))
  have hz : H ∣ (b*n*w)^2 := by
    refine ⟨d*(b*n),?_⟩
    calc
      _ = (b*n*w^2)*(b*n) := by ring
      _ = _ := by rw [← eh]; ring
  have rh := (radical_dvd_radical hz (by positivity)).trans (radical_pow_dvd.trans support)
  have rr : radical (x*y*H) ∣ x*(k*v)*(6*s*w) := radical_mul_dvd.trans
    (mul_dvd_mul (radical_mul_dvd.trans (mul_dvd_mul radical_dvd_self ry)) rh)
  have xd : x*d=C := by apply Nat.eq_of_mul_eq_mul_right cp; calc
                                        _ = x*(C*d) := by ring
                                        _ = C*C := ex.trans (pow_two C)
  have xp : 0 < x := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at xd; omega
  have cost : g*k=(a*F)*t := by rw [hk]; calc
                                      _ = (g/t*t)*k := by rw [gt]
                                      _ = _ := by ring
  calc
    _ ≤ (x*(k*v)*(6*s*w))*d^2 := Nat.mul_le_mul_right _ (Nat.le_of_dvd (by positivity) rr)
    _ = 6*(x*d)*d*k*v*s*w := by ring
    _ = 6*(g*k)*v*s*w := by rw [xd]; dsimp [g]; ring
    _ = 6*(a*F)*t*v*s*w := by rw [cost]; ring
    _ ≤ 6*(a*F)*9*v*s*w := by gcongr; exact Nat.le_of_dvd (by decide) cube
    _ = _ := by ring

/-- Squaring eliminates the square root from the second height/radical ratio. -/
theorem second_ratio_of_estimates {R H d n s v a b w F : ℕ}
    (dp : 0 < d) (np : 0 < n) (sd : s ≤ d) (fe : F ≤ 2*b*w)
    (he : H*d=b*n*w^2) (vv : v^2 ≤ 3*n) (rad : R*d^2 ≤ 54*v*a*s*w*F) :
    n*R^2 ≤ 1728^2*a^2*H^2 := by
  have h : R*n ≤ 108*v*a*H := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos dp 2)
    calc
      _ = (R*d^2)*n := by ring
      _ ≤ (54*v*a*s*w*F)*n := Nat.mul_le_mul_right _ rad
      _ ≤ (54*v*a*d*w*(2*b*w))*n := by gcongr
      _ = 108*v*a*(b*n*w^2)*d := by ring
      _ = _ := by rw [← he]; ring
  apply Nat.le_of_mul_le_mul_right _ np
  calc
    _ = (R*n)^2 := by ring
    _ ≤ (108*v*a*H)^2 := Nat.pow_le_pow_left h _
    _ = 108^2*v^2*a^2*H^2 := by ring
    _ ≤ 108^2*(3*n)*a^2*H^2 := by gcongr
    _ ≤ _ := by ring_nf; gcongr <;> norm_num

set_option maxHeartbeats 1500000 in
open UniqueFactorizationMonoid in
theorem second_abc_estimates {n j : ℕ} {K : ℝ} (bad : Bad n 3 j) (abc : RationalABC K) :
    let s := n.gcd j
    let A := j*(n-j)
    let B := (n-1)*(n-2)
    let a := A/(A.gcd B)
    let b := B/(A.gcd B)
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x.Coprime y ∧
      let H := x+y
      let R := radical (x*y*H)
      H*s ≤ 3*b*n^2 ∧ n*R^2 ≤ 1728^2*a^2*H^2 ∧ (H:ℝ)^9 ≤ K^9*(R:ℝ)^10 := by
  intro s A B a b
  obtain ⟨J,orient,hv,C,F,x,y,cp,fp,ce,fe,ex,ey,xp,yp,co,add,abc2⟩ := second_primitive_abc bad abc
  obtain ⟨four,hj,strict⟩ := cubic_row_reduction bad
  have same : J*(n-J)=A := by
    dsimp [A]; rcases orient with e|e <;> rw [e]
    rw [show n-(n-j)=j by omega,Nat.mul_comm]
  simp only [same] at ce fe ex ey add
  let D := n-1
  let G := J.gcd D
  let v := D/G
  let u := J/G
  let w := v-u
  let L := b*n*w^2
  let d := C.gcd L
  have jpos : 4 ≤ J := by rcases orient with e|e <;> omega
  have jhi : J+4 ≤ n := by rcases orient with e|e <;> omega
  have Dp : 0 < D := by dsimp [D]; omega
  have Gp : 0 < G := Nat.gcd_pos_of_pos_right J Dp
  have vp : 0 < v := Nat.div_pos (Nat.le_of_dvd Dp (Nat.gcd_dvd_right J D)) Gp
  have dp : 0 < d := Nat.gcd_pos_of_pos_left _ cp
  have wp : 0 < w := by
    have gw : G*w=n-J-1 := by dsimp [w,v,u]; rw [Nat.mul_sub,Nat.mul_div_cancel' (Nat.gcd_dvd_right J D),
                                      Nat.mul_div_cancel' (Nat.gcd_dvd_left J D)]; dsimp [D]; omega
    by_contra! h; simp [Nat.eq_zero_of_le_zero h] at gw; omega
  have Bp : 0 < B := Nat.mul_pos Dp (by omega)
  have gp := Nat.gcd_pos_of_pos_right A Bp
  have bp : 0 < b := Nat.div_pos (Nat.le_of_dvd Bp (Nat.gcd_dvd_right A B)) gp
  have sp : 0 < s := Nat.gcd_pos_of_pos_right n (by omega)
  have ag : a*(A.gcd B)=A := Nat.div_mul_cancel (Nat.gcd_dvd_left A B)
  have bg : b*(A.gcd B)=B := Nat.div_mul_cancel (Nat.gcd_dvd_right A B)
  have eq : a*B=b*(J*(n-J)) := by rw [same]; calc
                                              _ = a*(b*(A.gcd B)) := congrArg _ bg.symm
                                              _ = b*(a*(A.gcd B)) := by ring
                                              _ = _ := by rw [ag]
  have sj : s ∣ J := by
    rcases orient with e|e <;> rw [e]
    · exact Nat.gcd_dvd_right _ _
    · exact Nat.dvd_sub (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have ht := second_primitive_height four (by omega) (Nat.gcd_dvd_left n j) sj cp eq ce hv
  have den := second_denominator_at_D (by omega : 4 ≤ n) (Nat.coprime_div_gcd_div_gcd gp)
    (by rw [same]; simpa [A,Nat.mul_assoc] using cubic_D_dvd bad (even_row bad)) eq
  have vu : v.Coprime u := (Nat.coprime_div_gcd_div_gcd Gp).symm
  have vw : v.Coprime w := (Nat.coprime_self_sub_right (Nat.div_le_div_right (by dsimp [D]; omega : J ≤ D))).2 vu
  have cc : D.Coprime (n-2) := by rw [show D=n-2+1 by dsimp [D]; omega]; exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
  have vs := Nat.Coprime.of_dvd_left (show v ∣ D from ⟨G,(Nat.div_mul_cancel (Nat.gcd_dvd_right J D)).symm⟩) cc
  have square := second_common_square ce vu vw vs den.1
  have cube := second_common_cube cp dp vp (Nat.gcd_dvd_left C L) square
  have he : (x+y)*d=L := by rw [add]; exact Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have rb := second_radical_bound cp dp vp wp bp (by omega : 0 < n) sp yp ex ey he cube (second_height_radical bad orient)
  have ratio := second_ratio_of_estimates dp (by omega : 0 < n) (Nat.le_of_dvd dp ht.1)
    (by change F+a*v=2*b*w at fe; omega : F ≤ 2*b*w) he
    (hv.trans (Nat.mul_le_mul_left 3 (Nat.sub_le n 1))) rb
  exact ⟨x,y,xp,yp,co,by rw [add]; exact ht.2,ratio,abc2⟩

private theorem cubic_from_integral_estimates {n s a b H I R T K : ℝ}
    (np : 0 < n) (sp : 0 < s) (ap : 0 < a) (ab : a ≤ b)
    (hp : 0 < H) (ip : 0 < I) (rp : 0 < R) (tp : 0 < T) (kp : 0 < K)
    (h1 : H*(b^3*s^2) ≤ 108*a*n^3) (r1 : R*b^2*s ≤ 3888*a*H)
    (h2 : I*s ≤ 3*b*n^2) (r2 : n*T^2 ≤ 1728^2*a^2*I^2)
    (abc1 : H^9 ≤ K^9*R^10) (abc2 : I^9 ≤ K^9*T^10) :
    n*s^48 < cubicBound K := by
  let P := b^2*s/a
  let Q := s*a
  have bp := ap.trans_le ab
  have pq : Q ≤ P := by
    apply (le_div_iff₀ ap).2
    calc
      _ = a^2*s := by dsimp [Q]; ring
      _ ≤ _ := by gcongr
  have rh : P*R ≤ 3888*H := by
    calc
      _ = (R*b^2*s)/a := by dsimp [P]; ring
      _ ≤ _ := (div_le_iff₀ ap).2 (by linarith only [r1])
  have hh : H^2*P^3*Q ≤ 108^2*n^6 := by
    have small : H*(b^3*s^2)/a ≤ 108*n^3 := (div_le_iff₀ ap).2 (by linarith only [h1])
    calc
      _ = (H*(b^3*s^2)/a)^2 := by dsimp [P,Q]; field_simp
      _ ≤ (108*n^3)^2 := pow_le_pow_left₀ (by positivity) small 2
      _ = _ := by ring
  have rt : n*s^2*T^2 ≤ 1728^2*Q^2*I^2 := by
    calc
      _ = (n*T^2)*s^2 := by ring
      _ ≤ (1728^2*a^2*I^2)*s^2 := by gcongr
      _ = _ := by dsimp [Q]; ring
  have ht : I^2*s^4 ≤ 3^2*n^4*P*Q := by
    calc
      _ = (I*s)^2*s^2 := by ring
      _ ≤ (3*b*n^2)^2*s^2 := by gcongr
      _ = _ := by dsimp [P,Q]; field_simp
  have e := cubic_height_step (a := 3888) (b := 108) (c := 1728) (d := 3) (P := P) (Q := Q)
    np sp.le (by dsimp [P]; positivity) (by dsimp [Q]; positivity)
    kp hp ip rp tp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    abc1 abc2 rh hh rt ht
  unfold cubicBound
  exact cubic_elimination (A := 3888^20*108^2) (B := 1728^20*3^2) (D := 2^900)
    (by positivity) (by positivity) (by positivity)
    (by exact_mod_cast cubic_constant) np sp.le (by dsimp [Q]; positivity) pq kp e.1 e.2

open UniqueFactorizationMonoid in
/-- The cubic branch uses only the stated rational abc assumption. -/
theorem cubic_row_bound {n j : ℕ} {K : ℝ} (abc : RationalABC K) (bad : Bad n 3 j) :
    (n:ℝ)*(n.gcd j:ℝ)^48 < cubicBound K := by
  obtain ⟨x,y,xp,yp,_,h1,r1,abc1⟩ := first_abc_estimates bad abc
  obtain ⟨u,v,up,vp,_,h2,r2,abc2⟩ := second_abc_estimates bad abc
  obtain ⟨_,hj,strict⟩ := cubic_row_reduction bad
  let A := j*(n-j)
  let B := (n-1)*(n-2)
  let a := A/(A.gcd B)
  let b := B/(A.gcd B)
  have Ap : 0 < A := Nat.mul_pos (by omega) (by omega)
  have ap : 0 < a := Nat.div_pos (Nat.le_of_dvd Ap (Nat.gcd_dvd_left A B))
    (Nat.gcd_pos_of_pos_left B Ap)
  have ab : a ≤ b := Nat.div_le_div_right (Nat.mul_le_mul (by omega : j ≤ n-1) (by omega : n-j ≤ n-2))
  exact cubic_from_integral_estimates (a := (a:ℝ)) (b := (b:ℝ))
    (H := ((x+y:ℕ):ℝ)) (I := ((u+v:ℕ):ℝ))
    (R := (radical (x*y*(x+y)):ℕ)) (T := (radical (u*v*(u+v)):ℕ))
    (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast Nat.gcd_pos_of_pos_right n (by omega : 0 < j))
    (by exact_mod_cast ap) (by exact_mod_cast ab)
    (by positivity) (by positivity) (by exact_mod_cast Nat.radical_pos _) (by exact_mod_cast Nat.radical_pos _)
    (lt_of_lt_of_le zero_lt_one abc.1) (by exact_mod_cast h1) (by exact_mod_cast r1)
    (by exact_mod_cast h2) (by exact_mod_cast r2) abc1 abc2

/-- Full old-draft row bound with the quoted index and rough-part results. -/
theorem full_row_bound {n i j : ℕ} {K : ℝ} (abc : RationalABC K)
    (inputs : IndexInputs) (bad : Bad n i j) :
    (n:ℝ) < max (cubicBound K) (highBound K) := by
  apply row_bound_of_cubic abc inputs bad
  rintro rfl
  exact cubic_row_bound abc bad

theorem full_power_row_bound {n i j H : ℕ} (lower : 2^14 ≤ H)
    (abc : RationalABC ((2:ℝ)^H)) (inputs : IndexInputs) (bad : Bad n i j) :
    (n:ℝ) < (2:ℝ)^(900+69*H) := by
  apply explicit_row_bound_of_cubic lower abc inputs bad
  rintro rfl
  exact cubic_row_bound abc bad

def towerHeight (t : ℕ) : ℕ := 2^t

private theorem towerHeight_lower {t : ℕ} (ht : 14 ≤ t) : 2^14 ≤ towerHeight t :=
  towerExponent_large ht

attribute [irreducible] towerHeight

/-- Binary tower T_r(t), kept symbolic even at large arguments. -/
def binaryTower : ℕ → ℕ → ℕ
  | 0, t => t
  | r+1, t => towerHeight (binaryTower r t)

private theorem tower_lower {t : ℕ} (ht : 14 ≤ t) (r : ℕ) :
    2^14 ≤ binaryTower (r+1) t := by
  induction r with
  | zero => exact towerHeight_lower ht
  | succ r ih => exact towerHeight_lower ((by decide : 14 ≤ 2^14).trans ih)

attribute [irreducible] binaryTower

/-- OpenAI, The abc conjecture, Theorem A. At ε = 1/9, N = 1 + 9 = 10.
The multiplier is 2^openAIHeight = T₆(10¹⁶). -/
abbrev openAIHeight := binaryTower 5 (10^16)

theorem openAIHeight_lower : 2^14 ≤ openAIHeight :=
  @tower_lower (10^16) (by decide) 4

/-- General multiplier interface specialized to the revised paper. -/
theorem full_explicit_row_bound {n i j : ℕ}
    (abc : RationalABC ((2:ℝ)^openAIHeight)) (inputs : IndexInputs) (bad : Bad n i j) :
    (n:ℝ) < (2:ℝ)^(900+69*openAIHeight) :=
  @full_power_row_bound n i j openAIHeight openAIHeight_lower abc inputs bad

open UniqueFactorizationMonoid in
/-- Theorem A at ε = 1/9, with the maximum raised to the ninth power. -/
def EffectiveABCAtNinth (H : ℕ) : Prop :=
  ∀ x y z : ℕ, 0 < x → 0 < y → x+y=z → x.Coprime y →
    (z:ℝ)^9 ≤ max (((2:ℝ)^H)^9) (((radical (x*y*z) : ℕ):ℝ)^10)

open UniqueFactorizationMonoid in
theorem rationalABC_of_effective {H : ℕ} (bound : EffectiveABCAtNinth H) :
    RationalABC ((2:ℝ)^H) := by
  have hk : (1:ℝ) ≤ 2^H := one_le_pow₀ (by norm_num)
  refine ⟨hk,?_⟩
  intro x y z hx hy cop sum
  have hr : (1:ℝ) ≤ ((radical (x*y*z) : ℕ):ℝ) := by
    exact_mod_cast (Nat.radical_pos (x*y*z) : 1 ≤ radical (x*y*z))
  exact (bound x y z hx hy sum cop).trans (max_le
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hr))
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hk)))

/-- All indices, starting from the maximum form of OpenAI's Theorem A. -/
theorem openAI_row_bound {n i j : ℕ} (bound : EffectiveABCAtNinth openAIHeight)
    (inputs : IndexInputs) (bad : Bad n i j) :
    (n:ℝ) < (2:ℝ)^(900+69*openAIHeight) :=
  full_explicit_row_bound (rationalABC_of_effective bound) inputs bad

end Erdos699.OldDraft
