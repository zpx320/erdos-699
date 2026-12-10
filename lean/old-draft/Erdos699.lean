import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Multiplicity
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

namespace Erdos699

/-- A counterexample to the original, non-strict prime threshold. -/
structure Bad (n i j : ℕ) : Prop where
  pos : 1 ≤ i
  indices : i < j
  half : 2 * j ≤ n
  excludes : ∀ p : ℕ, p.Prime → i ≤ p → p ∣ n.choose i → p ∣ n.choose j → False

theorem Bad.three_le {n i j} (b : Bad n i j) : 3 ≤ i := by
  have hi := b.pos
  have hij := b.indices
  have hj := b.half
  by_contra! small
  have cop : Nat.Coprime (n.choose i) (n.choose j) := by
    by_contra h
    obtain ⟨p, hp, h₁, h₂⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    exact b.excludes p hp (by have := hp.two_le; omega) h₁ h₂
  have divides : n.choose i ∣ j.choose i := cop.dvd_of_dvd_mul_left
    ⟨_, Nat.choose_mul hij.le⟩
  have upper := Nat.le_of_dvd (Nat.choose_pos hij.le) divides
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  have mono := Nat.choose_le_choose (k+1) (by omega : j+1 ≤ n)
  rw [Nat.choose_succ_succ] at mono
  have := Nat.choose_pos (by omega : k ≤ j)
  change n.choose (k+1) ≤ j.choose (k+1) at upper
  exact (Nat.not_lt_of_ge upper) (lt_of_lt_of_le (by exact Nat.lt_add_of_pos_left this) mono)

noncomputable def cubicBound (K : ℝ) : ℝ := 2^900 * K^69
attribute [irreducible] cubicBound

set_option maxRecDepth 20000 in
/-- Elimination in the cubic case, after clearing the twentieth roots in
the two height/radical estimates. -/
theorem cubic_elimination {n s P Q K A B D : ℝ} (hA : 0 < A) (hB : 0 < B) (hD : 0 < D)
    (coeff : B^12 * A^11 < D^6) (hn : 0 < n) (hs : 0 ≤ s)
    (hq : 0 < Q) (hpq : Q ≤ P) (hk : 0 < K)
    (first : P^23 * Q ≤ A * K^18 * n^6)
    (second : n^6 * s^24 ≤ B * K^18 * P * Q^21) :
    n * s^48 < D * K^69 := by
  have hp := hq.trans_le hpq
  have mono : (P * Q^21)^12 ≤ (P^23 * Q)^11 := calc
    _ = (P^12 * Q^11) * Q^241 := by ring
    _ ≤ (P^12 * Q^11) * P^241 := by gcongr
    _ = _ := by ring
  have big : (n * s^48)^6 * n^66 ≤ (B^12 * A^11 * K^414) * n^66 := calc
    _ = (n^6 * s^24)^12 := by ring
    _ ≤ ((B * K^18 * P * Q^21)^12) := by gcongr
    _ = (B * K^18)^12 * (P * Q^21)^12 := by ring
    _ ≤ (B * K^18)^12 * (P^23 * Q)^11 := by gcongr
    _ ≤ (B * K^18)^12 * (A * K^18 * n^6)^11 := by gcongr
    _ = _ := by ring
  have cancel : (n * s^48)^6 ≤ B^12 * A^11 * K^414 := by
    have pos : 0 < n^66 := by positivity
    by_contra! opp
    exact big.not_gt (mul_lt_mul_of_pos_right opp pos)
  have strict : (n * s^48)^6 < (D * K^69)^6 := calc
    _ ≤ B^12 * A^11 * K^414 := cancel
    _ < D^6 * K^414 := by gcongr
    _ = _ := by ring
  by_contra! h
  exact strict.not_ge (pow_le_pow_left₀ (by positivity) h 6)

set_option exponentiation.threshold 6000 in
theorem cubic_constant : ((1728^20 * 3^2)^12 * (3888^20 * 108^2)^11 : ℕ) < (2^900)^6 := by decide

set_option maxRecDepth 20000 in
/-- Clear denominators in H ≥ n/(2M), abc, and R < L n^(6/7),
where L is the radical coefficient M³ C from the paper. -/
theorem middle_elimination {n H R K M L : ℝ} (hn : 0 < n) (hH : 0 ≤ H)
    (hR : 0 ≤ R) (hK : 0 < K) (hM : 0 < M) (hL : 0 < L)
    (height : n ≤ (2*M)*H) (abc : H^9 ≤ K^9 * R^10)
    (radical : R^7 < L^7 * n^6) :
    n^3 < (2*M)^63 * K^63 * L^70 := by
  have big : n^3 * n^60 < ((2*M)^63 * K^63 * L^70) * n^60 := calc
    _ = n^63 := by ring
    _ ≤ ((2*M)*H)^63 := by gcongr
    _ = (2*M)^63 * (H^9)^7 := by ring
    _ ≤ (2*M)^63 * (K^9 * R^10)^7 := by gcongr
    _ = ((2*M)^63 * K^63) * (R^7)^10 := by ring
    _ < ((2*M)^63 * K^63) * (L^7 * n^6)^10 := by gcongr
    _ = _ := by ring
  by_contra! opp
  exact big.not_ge (mul_le_mul_of_nonneg_right opp (by positivity))

/-- The first cubic identity, proved over the integers so that no
truncated subtraction or division is implicit. -/
theorem first_cubic_identity {N h s m T w Z : ℤ} (ht : T ≠ 0)
    (row : 2*T = s*N-2) (hm : m*(s*N-1) = 3*h*(N-h))
    (hw : w*T = m*(N-2*h)) (hz : Z*T^2 = m^2*(s^2*m-3)) :
    3*w^2 + Z*N^2 = 4*m^3 := by
  apply mul_right_cancel₀ (pow_ne_zero 2 ht)
  calc
    (3*w^2 + Z*N^2)*T^2 = 3*(w*T)^2 + (Z*T^2)*N^2 := by ring
    _ = 3*(m*(N-2*h))^2 + m^2*(s^2*m-3)*N^2 := by rw [hw,hz]
    _ = m^3*(s*N-2)^2 +
        4*m^2*(m*(s*N-1)-3*h*(N-h)) := by ring
    _ = 4*m^3*T^2 := by rw [← row,hm]; ring

/-- The second cubic identity before dividing by the common divisor. -/
theorem second_cubic_identity {a b u v w C F n : ℤ}
    (hw : w = v-u) (hc : C = a*v^2-b*u*w)
    (hf : F = 2*b*w-a*v) (hn : C*n = b*u^2+2*a*v^2) :
    C^2 + a*v^3*F = b*C*n*w^2 := by
  calc
    _ = b*(b*u^2+2*a*v^2)*w^2 := by rw [hc,hf,hw]; ring
    _ = _ := by rw [← hn]; ring


private theorem carry_remainder_lt {n i d : ℕ} (hi : i ≤ n) (hd : 0 < d)
    (carry : d ≤ i % d + (n-i) % d) : n % d < i % d := by
  have h₁ := Nat.mod_lt i hd
  have h₂ := Nat.mod_lt (n-i) hd
  calc
    n % d = (i % d + (n-i) % d) % d := by
      rw [← Nat.add_mod, Nat.add_sub_of_le hi]
    _ = i % d + (n-i) % d - d := by
      rw [Nat.mod_eq_sub_mod carry, Nat.mod_eq_of_lt (by omega)]
    _ < i % d := by omega

/-- Every full prime power dividing a binomial coefficient occurs in
one member of the numerator interval, even when it does not divide i!. -/
theorem prime_power_location {p k n i : ℕ} (hp : p.Prime) (hi : 0 < i)
    (hin : i ≤ n) (divides : p^k ∣ n.choose i) :
    ∃ r < i, p^k ∣ n-r := by
  classical
  by_cases hk : k = 0
  · exact ⟨0,hi,by simp [hk]⟩
  let S := (Finset.Ico 1 (Nat.log p n + 1)).filter
    (fun a => p^a ≤ i % p^a + (n-i) % p^a)
  have count : k ≤ S.card := by
    have h := pow_dvd_iff_le_emultiplicity.mp divides
    rw [hp.emultiplicity_choose hin (Nat.lt_succ_self _)] at h
    exact_mod_cast h
  have exists_high : ∃ a ∈ S, k ≤ a := by
    by_contra! h
    have sub : S ⊆ Finset.Ico 1 k := by
      intro a ha
      exact Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp (Finset.mem_filter.mp ha).1).1,h a ha⟩
    have bound := Finset.card_le_card sub
    rw [Nat.card_Ico] at bound
    omega
  obtain ⟨a,ha,hka⟩ := exists_high
  have hrem := carry_remainder_lt hin (pow_pos hp.pos a) (Finset.mem_filter.mp ha).2
  refine ⟨n % p^a,lt_of_lt_of_le hrem (Nat.mod_le _ _),?_⟩
  exact (pow_dvd_pow p hka).trans (Nat.dvd_sub_mod _)

/-- In a bad triple, every active prime imposes a residue constraint at
every positive power, including the prime equal to the threshold. -/
theorem Bad.residue_le {n i j p a : ℕ} (b : Bad n i j) (hp : p.Prime)
    (active : p ∣ n.choose i) (threshold : i ≤ p) (ha : 0 < a) :
    j % p^a ≤ n % p^a := by
  classical
  have hj := b.half
  have hjn : j ≤ n := by omega
  let d := p^a
  have sum_mod : (j % d + (n-j) % d) % d = n % d := by
    rw [← Nat.add_mod, Nat.add_sub_of_le hjn]
  by_contra! h
  have carry : d ≤ j % d + (n-j) % d := by
    by_contra! small
    rw [Nat.mod_eq_of_lt small] at sum_mod
    change n % d < j % d at h
    omega
  let top := max a (Nat.log p n) + 1
  have mem : a ∈ (Finset.Ico 1 top).filter
      (fun k => p^k ≤ j % p^k + (n-j) % p^k) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨ha,Nat.lt_succ_of_le (le_max_left _ _)⟩,carry⟩
  have one := Finset.card_pos.mpr ⟨a,mem⟩
  apply b.excludes p hp threshold active
  rw [← pow_one p, pow_dvd_iff_le_emultiplicity,
    hp.emultiplicity_choose hjn (Nat.lt_succ_of_le (le_max_right a _))]
  exact_mod_cast one


/-- Product of the complete prime-power factors of m with prime at least i. -/
def roughPart (i m : ℕ) : ℕ :=
  (m.factorization.filter (fun p => i ≤ p)).prod (· ^ ·)

def smallPart (i m : ℕ) : ℕ :=
  (m.factorization.filter (fun p => p < i)).prod (· ^ ·)

theorem split_prime_parts {m : ℕ} (i : ℕ) (hm : m ≠ 0) :
    smallPart i m * roughPart i m = m := by
  have split : m.factorization.filter (fun p => p < i) +
      m.factorization.filter (fun p => i ≤ p) = m.factorization := by
    ext p
    by_cases h : p < i
    · simp [Finsupp.filter_apply,h,not_le.mpr h]
    · simp [Finsupp.filter_apply,h,le_of_not_gt h]
  have eq := congrArg (fun e : ℕ →₀ ℕ => e.prod (· ^ ·)) split
  simpa [smallPart,roughPart,Finsupp.prod_add_index' (by simp) Nat.pow_add,
    Nat.prod_factorization_pow_eq_self hm] using eq

/-- Denominator-free comparison of the two binomial coefficients. -/
theorem choose_ratio_lower {n j : ℕ} (hjn : j ≤ n) (k : ℕ) :
    n^k * j.choose k ≤ j^k * n.choose k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have step : n*(j-k) ≤ j*(n-k) := by
      rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_comm j n]
      exact Nat.sub_le_sub_left (Nat.mul_le_mul_right k hjn) _
    apply (Nat.le_of_mul_le_mul_right _ (Nat.succ_pos k))
    calc
      (n^(k+1)*j.choose (k+1))*(k+1) = (n^k*j.choose k)*(n*(j-k)) := by
        rw [Nat.mul_assoc, Nat.choose_succ_right_eq, pow_succ]; ac_rfl
      _ ≤ (j^k*n.choose k)*(j*(n-k)) := Nat.mul_le_mul ih step
      _ = (j^(k+1)*n.choose (k+1))*(k+1) := by
        rw [Nat.mul_assoc (j^(k+1)), Nat.choose_succ_right_eq, pow_succ]; ac_rfl

/-- Integer form of the averaging step for the two largest factors. -/
theorem two_largest_product (S : Finset ℕ) (w : ℕ → ℕ) (hs : 2 ≤ S.card) :
    ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ (∏ a ∈ S, w a)^2 ≤ (w p*w q)^S.card := by
  classical
  obtain ⟨p,hp,top⟩ := S.exists_max_image w (Finset.card_pos.mp (by omega))
  have hc := Finset.card_erase_of_mem hp
  obtain ⟨q,hq,second⟩ := (S.erase p).exists_max_image w (Finset.card_pos.mp (by omega))
  let R := (S.erase p).erase q
  have hqS := Finset.mem_of_mem_erase hq
  have hc₂ := Finset.card_erase_of_mem hq
  have hcard : S.card = R.card + 2 := by dsimp [R]; omega
  have rest : (∏ a ∈ R, w a)^2 ≤ (w p*w q)^R.card := calc
    _ = ∏ a ∈ R, (w a)^2 := by rw [Finset.prod_pow]
    _ ≤ ∏ _a ∈ R, (w p*w q) := by
      apply Finset.prod_le_prod'
      intro a ha
      have he := Finset.mem_of_mem_erase ha
      rw [pow_two]
      exact Nat.mul_le_mul (top a (Finset.mem_of_mem_erase he)) (second a he)
    _ = _ := by simp
  refine ⟨p,hp,q,hqS,(Finset.ne_of_mem_erase hq).symm,?_⟩
  have split : (∏ a ∈ S, w a) = (∏ a ∈ R, w a)*(w p*w q) := by
    rw [← S.prod_erase_mul w hp, ← (S.erase p).prod_erase_mul w hq]
    dsimp [R]; ac_rfl
  rw [split,mul_pow,hcard,pow_add]
  exact Nat.mul_le_mul_right _ rest

/-- All primes below the threshold participate, including those with exponent zero. -/
theorem smallPart_eq_product (i m : ℕ) :
    smallPart i m = ∏ p ∈ (Finset.range i).filter Nat.Prime, p^m.factorization p := by
  classical
  let e := m.factorization.filter (fun p => p < i)
  change (∏ p ∈ e.support, p^e p) = _
  have sub : e.support ⊆ (Finset.range i).filter Nat.Prime := by
    intro p hp
    have ne := Finsupp.mem_support_iff.mp hp
    by_cases h : p < i
    · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h,?_⟩
      by_contra np
      exact ne (by simp [e,Finsupp.filter_apply,h,Nat.factorization_eq_zero_of_not_prime _ np])
    · exact False.elim (ne (by simp [e,Finsupp.filter_apply,h]))
  calc
    _ = ∏ p ∈ (Finset.range i).filter Nat.Prime, p^e p := by
      apply Finset.prod_subset sub
      intro p _ hp
      simp [Finsupp.notMem_support_iff.mp hp]
    _ = _ := by
      apply Finset.prod_congr rfl
      intro p hp
      simp [e,Finsupp.filter_apply,Finset.mem_range.mp (Finset.mem_filter.mp hp).1]

/-- Two prime powers in the numerator interval, with their quantitative
product bound in denominator-free form. -/
theorem extract_pair {n i : ℕ} (hi : 4 ≤ i) (hin : i ≤ n) :
    let S := (Finset.range i).filter Nat.Prime
    let m := n.choose i
    ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧
      (∃ r < i, p^m.factorization p ∣ n-r) ∧
      (∃ t < i, q^m.factorization q ∣ n-t) ∧
      n^(2*i) ≤ (i^i * roughPart i m)^2 *
        (p^m.factorization p * q^m.factorization q)^S.card := by
  classical
  dsimp only
  let S := (Finset.range i).filter Nat.Prime
  let m := n.choose i
  have incl : ({2,3} : Finset ℕ) ⊆ S := by
    intro a ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),Nat.prime_two⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),Nat.prime_three⟩
  have two : 2 ≤ S.card := by simpa using Finset.card_le_card incl
  obtain ⟨p,hp,q,hq,ne,bound⟩ := two_largest_product S (fun a => a^m.factorization a) two
  refine ⟨p,hp,q,hq,ne,prime_power_location (Finset.mem_filter.mp hp).2 (by omega)
    hin (Nat.ordProj_dvd m p),prime_power_location (Finset.mem_filter.mp hq).2
    (by omega) hin (Nat.ordProj_dvd m q),?_⟩
  have base : n^i ≤ i^i*m := by simpa [m] using choose_ratio_lower hin i
  have hm : m ≠ 0 := (Nat.choose_pos hin).ne'
  have split := split_prime_parts i hm
  change n^(2*i) ≤ (i^i * roughPart i m)^2 * _
  calc
    _ = (n^i)^2 := by rw [← pow_mul,Nat.mul_comm i 2]
    _ ≤ (i^i*m)^2 := Nat.pow_le_pow_left base 2
    _ = (i^i * roughPart i m)^2 * (smallPart i m)^2 := by
      conv_lhs => rw [← split]
      ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by simpa [smallPart_eq_product,S] using bound)


/-- Coprime powers whose product exceeds n must occur at distinct positions. -/
theorem distinct_positions {n i r t U W : ℕ} (hi : i ≤ n) (hr : r < i)
    (hu : U ∣ n-r) (hw : W ∣ n-t) (cop : U.Coprime W) (big : n < U*W) :
    r ≠ t := by
  rintro rfl
  have div := cop.mul_dvd_of_dvd_of_dvd hu hw
  have bound := Nat.le_of_dvd (by omega : 0 < n-r) div
  omega

/-- Normalize two ordered positions into a primitive positive additive
triple and certify the lower height bound used before applying abc. -/
theorem primitive_interval_triple {n i r t : ℕ} (hrow : 2*i ≤ n)
    (hrt : r < t) (hti : t < i) :
    ∃ x y z g : ℕ, 0 < x ∧ 0 < y ∧ x.Coprime y ∧ x+y=z ∧
      x*g=n-t ∧ y*g=t-r ∧ z*g=n-r ∧ n ≤ (2*i)*z := by
  let a := n-t
  let d := t-r
  let g := a.gcd d
  have ha : 0 < a := by dsimp [a]; omega
  have hd : 0 < d := by dsimp [d]; omega
  have hg : 0 < g := Nat.gcd_pos_of_pos_left d ha
  have left : a/g*g=a := Nat.div_mul_cancel (Nat.gcd_dvd_left a d)
  have right : d/g*g=d := Nat.div_mul_cancel (Nat.gcd_dvd_right a d)
  have xpos : 0 < a/g := by
    by_contra! h; simp [Nat.eq_zero_of_le_zero h] at left; omega
  have ypos : 0 < d/g := by
    by_contra! h; simp [Nat.eq_zero_of_le_zero h] at right; omega
  have sum : (a/g+d/g)*g=n-r := by rw [Nat.add_mul,left,right]; dsimp [a,d]; omega
  refine ⟨a/g,d/g,a/g+d/g,g,xpos,ypos,Nat.coprime_div_gcd_div_gcd hg,rfl,left,right,sum,?_⟩
  have gle := Nat.le_of_dvd hd (Nat.gcd_dvd_right a d)
  have gi : g ≤ i := by dsimp [g,d] at gle ⊢; omega
  calc
    n ≤ 2*(n-r) := by omega
    _ = 2*((a/g+d/g)*g) := by rw [sum]
    _ ≤ 2*((a/g+d/g)*i) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ gi)
    _ = _ := by ac_rfl


open UniqueFactorizationMonoid in
/-- Removing the gcd before abc costs no additional primes. Each of the
two extracted powers contributes at most one copy of its base. -/
theorem interval_radical_dvd {x y z p q u v d α β : ℕ}
    (hx : x ∣ q^β*v) (hy : y ∣ d) (hz : z ∣ p^α*u)
    (hn : (q^β*v)*d*(p^α*u) ≠ 0) :
    radical (x*y*z) ∣ (q*v)*d*(p*u) := by
  have bound (a k b : ℕ) : radical (a^k*b) ∣ a*b :=
    radical_mul_dvd.trans (mul_dvd_mul (radical_pow_dvd.trans radical_dvd_self) radical_dvd_self)
  have whole := radical_dvd_radical (mul_dvd_mul (mul_dvd_mul hx hy) hz) hn
  exact whole.trans (radical_mul_dvd.trans (mul_dvd_mul
    (radical_mul_dvd.trans (mul_dvd_mul (bound q β v) radical_dvd_self)) (bound p α u)))


open UniqueFactorizationMonoid in
/-- Assumption (A) with its rational exponent cleared by taking ninth powers. -/
def RationalABC (K : ℝ) : Prop :=
  1 ≤ K ∧ ∀ x y z : ℕ, 0 < x → 0 < y → x.Coprime y → x+y=z →
    (z : ℝ)^9 ≤ K^9 * ((radical (x*y*z) : ℕ) : ℝ)^10

/-- Convert the product lower bound into the cofactor upper bound without
real logarithms or fractional powers. -/
theorem cofactor_estimate {n U W u v C : ℕ} (hn : 0 < n)
    (hu : U*u ≤ n) (hw : W*v ≤ n) (huv : 0 < u*v)
    (extracted : n^8 < C^7*(U*W)^7) : (u*v)^7 < C^7*n^6 := by
  have mult : (U*W)*(u*v) ≤ n^2 := by
    calc
      _ = (U*u)*(W*v) := by ac_rfl
      _ ≤ _ := by simpa [pow_two] using Nat.mul_le_mul hu hw
  have compare : (u*v)^7*n^8 < (C^7*n^6)*n^8 := calc
    _ < (u*v)^7*(C^7*(U*W)^7) := Nat.mul_lt_mul_of_pos_left extracted (pow_pos huv 7)
    _ = C^7*((U*W)*(u*v))^7 := by ring
    _ ≤ C^7*(n^2)^7 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left mult 7)
    _ = _ := by ring
  exact Nat.lt_of_mul_lt_mul_right compare


set_option maxRecDepth 20000 in
open UniqueFactorizationMonoid in
/-- The quantitative abc deduction for an ordered pair of extracted positions. -/
theorem middle_of_extracted_positions {K : ℝ} (abc : RationalABC K)
    {n i M C p q α β r t u v : ℕ} (hrow : 2*i ≤ n) (hrt : r < t)
    (hti : t < i) (hiM : i ≤ M) (hp : p.Prime) (hq : q.Prime)
    (hpi : p < i) (hqi : q < i) (hC : 0 < C)
    (hu : p^α*u = n-r) (hv : q^β*v = n-t)
    (extracted : n^8 < C^7*(p^α*q^β)^7) :
    (n : ℝ)^3 < (2*(M:ℝ))^63*K^63*((M:ℝ)^3*C)^70 := by
  obtain ⟨x,y,z,g,hx,hy,cop,sum,ex,ey,ez,height⟩ := primitive_interval_triple hrow hrt hti
  have hn : 0 < n := by omega
  have hu' : 0 < u := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hu; omega
  have hv' : 0 < v := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hv; omega
  have hd : 0 < t-r := by omega
  have pp := hp.pos
  have qp := hq.pos
  have mp : 0 < M := by omega
  have H := abc.2 x y z hx hy cop sum
  have rd := interval_radical_dvd (hx := Dvd.intro g (ex.trans hv.symm))
    (hy := Dvd.intro g ey) (hz := Dvd.intro g (ez.trans hu.symm))
    (hn := by positivity)
  have Rle := Nat.le_of_dvd (by positivity) rd
  have cof := cofactor_estimate hn (hu ▸ Nat.sub_le n r) (hv ▸ Nat.sub_le n t)
    (Nat.mul_pos hu' hv') extracted
  have pre : radical (x*y*z) ≤ M^3*(u*v) := calc
    _ ≤ _ := Rle
    _ = (q*p*(t-r))*(u*v) := by ac_rfl
    _ ≤ _ := by rw [pow_succ M 2,pow_two]; gcongr <;> omega
  have rad : (radical (x*y*z))^7 < (M^3*C)^7*n^6 := calc
    _ ≤ _ := Nat.pow_le_pow_left pre 7
    _ = (M^3)^7*(u*v)^7 := by rw [mul_pow]
    _ < (M^3)^7*(C^7*n^6) := Nat.mul_lt_mul_of_pos_left cof (by positivity)
    _ = _ := by ring
  apply middle_elimination (n := (n:ℝ)) (M := (M:ℝ)) (L := (M:ℝ)^3*(C:ℝ)) (K := K) (H := (z:ℝ)) (R := ((radical (x*y*z) : ℕ) : ℝ))
    (by exact_mod_cast hn) (by positivity) (by positivity) (lt_of_lt_of_le zero_lt_one abc.1)
    (by exact_mod_cast (by omega : 0 < M)) (by positivity)
  · exact_mod_cast height.trans (Nat.mul_le_mul_right z (Nat.mul_le_mul_left 2 hiM))
  · exact H
  · exact_mod_cast rad


/-- Denominator-cleared form of the exponent comparison for the external
rough-part estimate V < n^(A/B). -/
theorem rough_exponent_margin {V n A B i h : ℕ} (hn : 0 < n)
    (rough : V^B < n^A) (margin : 14*A + 8*h*B ≤ 14*i*B) :
    V^14 * n^(8*h) < n^(14*i) := by
  by_contra! opp
  have bound : (V^14 * n^(8*h))^B < (n^(14*i))^B := calc
    _ = (V^B)^14 * n^(8*h*B) := by rw [mul_pow,← pow_mul,← pow_mul,← pow_mul]; ac_rfl
    _ < (n^A)^14 * n^(8*h*B) := Nat.mul_lt_mul_of_pos_right
      (Nat.pow_lt_pow_left rough (by decide)) (pow_pos hn _)
    _ = n^(14*A+8*h*B) := by rw [pow_add,← pow_mul,Nat.mul_comm A 14]
    _ ≤ _ := by rw [← pow_mul]; exact Nat.pow_le_pow_right hn margin
  exact bound.not_ge (Nat.pow_le_pow_left opp B)

/-- The pair selected by averaging meets the strict size requirement. -/
theorem extracted_strength {n i h V C W : ℕ} (hC : 0 < C) (hh : 2 ≤ h)
    (scale : i^i ≤ C) (rough : V^14 * n^(8*h) < n^(14*i))
    (pair : n^(2*i) ≤ (i^i*V)^2 * W^h) : n^8 < C^7 * W^7 := by
  by_contra! opp
  have h1 : n^(14*i) ≤ ((i^i*V)^2 * W^h)^7 := by
    have e : 14*i = 2*i*7 := by omega
    rw [e,pow_mul]
    exact Nat.pow_le_pow_left pair 7
  apply rough.not_ge
  calc
    _ ≤ _ := h1
    _ = (i^i)^14 * V^14 * (W^7)^h := by
      rw [mul_pow,← pow_mul,mul_pow,← pow_mul,← pow_mul W 7 h,← pow_mul W h 7,Nat.mul_comm h 7]
    _ ≤ C^(7*h) * V^14 * (W^7)^h := by
      have le : (i^i)^14 ≤ C^(7*h) := (Nat.pow_le_pow_left scale 14).trans (Nat.pow_le_pow_right hC (by omega : 14 ≤ 7*h))
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ le)
    _ = V^14 * (C^7*W^7)^h := by rw [mul_pow,pow_mul]; ac_rfl
    _ ≤ V^14 * (n^8)^h := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left opp h)
    _ = _ := by rw [pow_mul]


set_option maxRecDepth 20000 in
/-- The complete finite-index reduction with the external rough exponent
and its numerical margin shown explicitly. -/
theorem middle_from_rough {n i j M A B : ℕ} {K : ℝ} (abc : RationalABC K)
    (bad : Bad n i j) (hi : 4 ≤ i) (hiM : i ≤ M)
    (rough : (roughPart i (n.choose i))^B < n^A)
    (margin : 14*A + 8*((Finset.range i).filter Nat.Prime).card*B ≤ 14*i*B) :
    n ≤ (M^M)^7 ∨ (n:ℝ)^3 < (2*(M:ℝ))^63*K^63*((M:ℝ)^3*(M^M:ℕ))^70 := by
  classical
  by_cases small : n ≤ (M^M)^7
  · exact Or.inl small
  right
  have row := bad.half
  have indices := bad.indices
  have hn : 0 < n := by omega
  have hrw : 2*i ≤ n := by omega
  let S := (Finset.range i).filter Nat.Prime
  have incl : ({2,3} : Finset ℕ) ⊆ S := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),Nat.prime_two⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),Nat.prime_three⟩
  have two : 2 ≤ S.card := by simpa using Finset.card_le_card incl
  have hM : 0 < M := by omega
  have hc := pow_pos hM M
  obtain ⟨p,hp,q,hq,ne,⟨r,hr,u,hu⟩,⟨t,ht,v,hv⟩,pair⟩ := extract_pair hi (by omega : i ≤ n)
  have scale : i^i ≤ M^M := (Nat.pow_le_pow_left hiM i).trans (Nat.pow_le_pow_right hM hiM)
  let U := p^(n.choose i).factorization p
  let W := q^(n.choose i).factorization q
  have strong : n^8 < (M^M)^7*(U*W)^7 :=
    extracted_strength hc two scale (rough_exponent_margin hn rough margin) pair
  have big : n < U*W := by
    by_contra! opp
    apply strong.not_ge
    calc
      _ ≤ n * n^7 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left opp 7)
      _ = _ := by ring
  obtain ⟨pl,pp⟩ := Finset.mem_filter.mp hp
  obtain ⟨ql,qp⟩ := Finset.mem_filter.mp hq
  have cop : U.Coprime W := ((Nat.coprime_primes pp qp).mpr ne).pow_left _ |>.pow_right _
  have diff := distinct_positions (by omega : i ≤ n) hr (U := U) (W := W)
    ⟨u,hu⟩ ⟨v,hv⟩ cop big
  rcases lt_or_gt_of_ne diff with lt | gt
  · exact middle_of_extracted_positions abc hrw lt ht hiM pp qp (Finset.mem_range.mp pl)
      (Finset.mem_range.mp ql) hc hu.symm hv.symm strong
  · exact middle_of_extracted_positions abc hrw gt hr hiM qp pp (Finset.mem_range.mp ql)
      (Finset.mem_range.mp pl) hc hv.symm hu.symm (by simpa [U,W,Nat.mul_comm] using strong)


theorem prime_count_half (i : ℕ) :
    ((Finset.range i).filter Nat.Prime).card ≤ i/2 := by
  let f := fun p : ℕ => if p=2 then 0 else p/2
  let S := (Finset.range i).filter Nat.Prime
  have map : ∀ p ∈ S, f p ∈ Finset.range (i/2) := by
    intro p hp
    obtain ⟨lt,prime⟩ := Finset.mem_filter.mp hp
    have := Finset.mem_range.mp lt
    have := prime.eq_two_or_odd
    apply Finset.mem_range.mpr
    dsimp [f]; split <;> omega
  have inj : Set.InjOn f (S : Set ℕ) := by
    intro p hp q hq eq
    have pp := (Finset.mem_filter.mp hp).2
    have qp := (Finset.mem_filter.mp hq).2
    have := pp.two_le
    have := qp.two_le
    have := pp.eq_two_or_odd
    have := qp.eq_two_or_odd
    dsimp [f] at eq
    split at eq <;> split at eq <;> omega
  simpa using Finset.card_le_card_of_injOn f map inj

def roughNumerator (i : ℕ) : ℕ := if i=4 then 17 else
  3*(2*i/3)*(2*i/3+1)

def roughDenominator (i : ℕ) : ℕ := if i=4 then 6 else
  2*(3*(2*i/3)+1-i)

theorem paper_margin {i : ℕ} (hi : 4 ≤ i) :
    14*roughNumerator i + 8*((Finset.range i).filter Nat.Prime).card*roughDenominator i
      ≤ 14*i*roughDenominator i := by
  by_cases small : i ≤ 6
  · have cases : i=4 ∨ i=5 ∨ i=6 := by omega
    rcases cases with rfl | rfl | rfl <;> decide
  have half := prime_count_half i
  have le : 8*((Finset.range i).filter Nat.Prime).card ≤ 4*i := by omega
  apply (Nat.add_le_add_left (Nat.mul_le_mul_right (roughDenominator i) le) _).trans
  simp only [roughNumerator,roughDenominator,if_neg (by omega : i ≠ 4)]
  let r := i/3-2
  have forms : (i=3*r+6 ∧ 2*i/3=2*r+4 ∧ 3*(2*i/3)+1-i=3*r+7) ∨
      (i=3*r+7 ∧ 2*i/3=2*r+4 ∧ 3*(2*i/3)+1-i=3*r+6) ∨
      (i=3*r+8 ∧ 2*i/3=2*r+5 ∧ 3*(2*i/3)+1-i=3*r+8) := by
    have rem : i=3*r+6 ∨ i=3*r+7 ∨ i=3*r+8 := by dsimp [r]; omega
    rcases rem with h | h | h
    · left
      have k : 2*i/3=2*r+4 := by omega
      exact ⟨h,k,by rw [k,h]; omega⟩
    · right; left
      have k : 2*i/3=2*r+4 := by omega
      exact ⟨h,k,by rw [k,h]; omega⟩
    · right; right
      have k : 2*i/3=2*r+5 := by omega
      exact ⟨h,k,by rw [k,h]; omega⟩
  rcases forms with ⟨h,k,d⟩ | ⟨h,k,d⟩ | ⟨h,k,d⟩ <;>
    rw [d,k,h] <;> ring_nf <;> omega

end Erdos699
