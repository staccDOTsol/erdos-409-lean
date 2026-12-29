/-
Erdos #409 (n -> phi(n) + 1 stopping time F(n)):
Standalone Lean 4.37.1 formalization (zero Mathlib, zero Std import,
zero sorry, zero native_decide, zero warnings, std-3 axioms only,
compiled with -DautoImplicit=false).

Main Theorem (Erdos409Sqrt.erdos409_sqrt_tight):
  For ALL n >= 1:
    stopTime n * stopTime n <= n
  i.e., F(n) <= sqrt(n).

Strictly sharpens Erdos409Tight.lean (2 * sqrt(n), 4 * n) by 2x (4x in n)
and Erdos409.lean (3 * sqrt(n), 9 * n) by 3x (9x in n).

Proof outline (pure elementary arithmetic, zero Mathlib):
  1. If n <= 1 or n is prime, F(n) = 0.
  2. If n >= 4 is even, m = phi(n) + 1 <= n / 2 + 1 < (Nat.sqrt n)^2 for all
     n >= 9; n in {4, 6, 8} are checked directly (F = 1 <= 2).
  3. If n >= 9 is odd composite with smallest prime factor p and q = n / p:
     - If p = q (n = p^2, p >= 3 odd prime), m = p^2 - p + 1. If m is prime,
       F(n) = 1 <= p. If m is composite with smallest factor r <= s = m / r,
       then p \nmid m forces s >= p + 1 and r >= 3, so
       m' = phi(m) + 1 <= m - r - s + 2 <= (p - 1)^2 - 2 < (p - 1)^2.
       By IH, F(m') <= p - 2, hence F(n) = F(m') + 2 <= p.
     - If q = p + 2 (twin primes), m = phi(n) + 1 <= p^2. If m < p^2, IH gives
       F(m) <= p - 1 so F(n) <= p. If m = p^2, then m2 = phi(p^2) + 1 =
       p^2 - p + 1. For p >= 17, twin primes force p % 3 = 2, so 3 | m2 and
       m3 = phi(m2) + 1 <= 2 * m2 / 3 + 1 <= (p - 3)^2. By IH, F(m3) <= p - 3,
       hence F(n) = F(m3) + 3 <= p. Small cases p in {3, 5, 11} checked directly.
     - If p < q and q >= p + 4: if p | q (n = p^2 * r, r >= p), then
       m <= n - p * r + 1 < (Nat.sqrt n)^2 for r >= 6; small cases n in
       {27, 45, 125} checked directly. If gcd(p, q) = 1, then
       m <= n - p - q + 2 < (Nat.sqrt n)^2 unconditionally.
-/

namespace Erdos409Sqrt

/-! ### Section 1: Minimal prime theory & Euler's totient (zero Mathlib) -/

def IsPrime (p : Nat) : Prop :=
  2 <= p ∧ ∀ d, d ∣ p -> d = 1 ∨ d = p

def isPrimeBool (n : Nat) : Bool :=
  if n < 2 then false
  else
    let rec go (d fuel : Nat) : Bool :=
      match fuel with
      | 0 => true
      | fuel + 1 =>
        if d * d > n then true
        else if n % d == 0 then false
        else go (d + 1) fuel
    go 2 n

theorem isPrimeBool_sound {n : Nat} (h : isPrimeBool n = true) : IsPrime n := by
  unfold isPrimeBool at h
  by_cases hn2 : n < 2
  · simp [hn2] at h
  · simp only [hn2, ite_false] at h
    have hgo : ∀ (d fuel : Nat), 2 <= d -> n <= d + fuel ->
        isPrimeBool.go n d fuel = true -> ∀ k, d <= k -> k * k <= n -> ¬ k ∣ n := by
      intro d fuel
      induction fuel generalizing d with
      | zero =>
        intro hd hle _ k hdk hk2
        have hk_ge2 : 2 <= k := by omega
        have hk_ge_d : d <= k := hdk
        have : n <= k := by omega
        have : 2 * k <= k * k := Nat.mul_le_mul_right k hk_ge2
        omega
      | succ fuel ih =>
        intro hd hle hg k hdk hk2
        simp only [isPrimeBool.go] at hg
        by_cases hgt : d * d > n
        · have : d * d <= k * k := Nat.mul_le_mul hdk hdk
          omega
        · simp only [hgt, ite_false] at hg
          by_cases hmod : n % d == 0
          · simp [hmod] at hg
          · simp only [hmod] at hg
            by_cases hkd : k = d
            · rw [hkd]
              intro ⟨t, ht⟩
              have : (n % d == 0) = true := by
                have : n % d = 0 := by rw [ht]; exact Nat.mul_mod_right d t
                simp [this]
              exact hmod this
            · exact ih (d + 1) (by omega) (by omega) hg k (by omega) hk2
    refine ⟨by omega, fun k hk => ?_⟩
    have hno := hgo 2 n (by decide) (by omega) h
    have hk_pos : 1 <= k := Nat.pos_of_dvd_of_pos hk (by omega)
    by_cases h1 : k = 1
    · exact Or.inl h1
    · by_cases hself : k = n
      · exact Or.inr hself
      · exfalso
        rcases hk with ⟨t, ht⟩
        have ht_ge2 : 2 <= t := by
          by_cases h0 : t = 0
          · rw [h0] at ht; simp at ht; omega
          · by_cases h1t : t = 1
            · rw [h1t] at ht; simp at ht; omega
            · omega
        by_cases hkt : k <= t
        · exact hno k (by omega) (by
            calc k * k <= k * t := Nat.mul_le_mul_left k hkt
              _ = n := ht.symm) ⟨t, ht⟩
        · exact hno t ht_ge2 (by
            calc t * t <= t * k := Nat.mul_le_mul_left t (by omega)
              _ = k * t := Nat.mul_comm t k
              _ = n := ht.symm) ⟨k, by rw [Nat.mul_comm]; exact ht⟩

theorem isPrimeBool_complete {n : Nat} (hp : IsPrime n) : isPrimeBool n = true := by
  unfold isPrimeBool
  have hn2 : ¬ n < 2 := by have := hp.1; omega
  simp only [hn2, ite_false]
  have hgo : ∀ (fuel d : Nat), 2 <= d ->
      isPrimeBool.go n d fuel = true := by
    intro fuel
    induction fuel with
    | zero => intro d _; rfl
    | succ fuel ih =>
      intro d hd
      simp only [isPrimeBool.go]
      by_cases hgt : d * d > n
      · simp [hgt]
      · simp only [hgt, ite_false]
        have hnd : n % d ≠ 0 := by
          intro h0
          have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero h0
          rcases hp.2 d hdvd with h1 | hself
          · omega
          · have : d * d >= 2 * d := Nat.mul_le_mul_right d hd
            omega
        have hbeq : (n % d == 0) = false := by
          cases h : (n % d == 0) with
          | false => rfl
          | true =>
            have : n % d = 0 := by simpa using h
            exact absurd this hnd
        simp [hbeq]
        exact ih (d + 1) (by omega)
  exact hgo n 2 (by decide)

theorem isPrimeBool_iff {n : Nat} : isPrimeBool n = true ↔ IsPrime n :=
  ⟨isPrimeBool_sound, isPrimeBool_complete⟩

/-- Euler's totient counted directly via `gcd`. -/
def phiAux (n : Nat) : Nat -> Nat
  | 0 => 0
  | k + 1 => (if Nat.gcd n (k + 1) = 1 then 1 else 0) + phiAux n k

def phi (n : Nat) : Nat := phiAux n n

theorem phiAux_le (n k : Nat) : phiAux n k <= k := by
  induction k with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [phiAux]
    split <;> omega

theorem phi_le (n : Nat) : phi n <= n := phiAux_le n n

/-- Exact counting bound: for any `d >= 2` dividing `n`, `phi n + n / d <= n`. -/
theorem phiAux_add_div_le {n d : Nat} (hd : 2 <= d) (hdn : d ∣ n) (k : Nat) :
    phiAux n k + k / d <= k := by
  induction k with
  | zero => simp [phiAux]
  | succ k ih =>
    simp only [phiAux]
    by_cases hdiv : d ∣ k + 1
    · have hgcd : Nat.gcd n (k + 1) ≠ 1 := by
        intro h1
        have : d ∣ Nat.gcd n (k + 1) := Nat.dvd_gcd hdn hdiv
        rw [h1] at this
        have := Nat.le_of_dvd (by decide : 0 < 1) this
        omega
      have hinc : (k + 1) / d = k / d + 1 := by
        rcases hdiv with ⟨t, ht⟩
        have hdt : d * t = k + 1 := ht.symm
        have ht1 : 1 <= t := by by_cases h0 : t = 0; rw [h0] at hdt; simp at hdt; omega
        have hk_eq : k = d * (t - 1) + (d - 1) := by
          have : d * t = d * (t - 1) + d := by
            calc d * t = d * ((t - 1) + 1) := by rw [Nat.sub_add_cancel ht1]
              _ = d * (t - 1) + d := by rw [Nat.mul_add, Nat.mul_one]
          omega
        have h1 : (k + 1) / d = t := by
          rw [<- hdt, Nat.mul_div_right t (by omega : 0 < d)]
        have h2 : k / d = t - 1 := by
          rw [hk_eq, Nat.mul_add_div (by omega : 0 < d), Nat.div_eq_of_lt (by omega : d - 1 < d),
            Nat.add_zero]
        omega
      simp only [hgcd, ite_false]
      omega
    · have hsame : (k + 1) / d = k / d := by
        have hmod : (k + 1) % d ≠ 0 := fun h => hdiv (Nat.dvd_of_mod_eq_zero h)
        have hdiv_eq : k / d = (k + 1) / d := by
          have h1 : (k + 1) = d * ((k + 1) / d) + (k + 1) % d := (Nat.div_add_mod (k + 1) d).symm
          have hpos : 1 <= (k + 1) % d := by omega
          have hk_eq : k = d * ((k + 1) / d) + ((k + 1) % d - 1) := by omega
          have hlt : (k + 1) % d - 1 < d := by
            have := Nat.mod_lt (k + 1) (by omega : 0 < d); omega
          conv => lhs; rw [hk_eq]
          rw [Nat.mul_add_div (by omega : 0 < d), Nat.div_eq_of_lt hlt, Nat.add_zero]
        exact hdiv_eq.symm
      rw [hsame]
      split <;> omega

theorem phi_add_div_le {n d : Nat} (hd : 2 <= d) (hdn : d ∣ n) :
    phi n + n / d <= n :=
  phiAux_add_div_le hd hdn n

theorem phi_lt_self {n : Nat} (hn : 2 <= n) : phi n < n := by
  have := phi_add_div_le hn (Nat.dvd_refl n)
  rw [Nat.div_self (by omega : 0 < n)] at this
  omega

/-- Every `n >= 2` has a prime divisor `p` with `p * p <= n` if `n` is composite. -/
theorem exists_small_prime_dvd {n : Nat} (hn : 2 <= n) (hcomp : ¬ IsPrime n) :
    ∃ p, IsPrime p ∧ p ∣ n ∧ p * p <= n := by
  have hex : ∃ d, d ∣ n ∧ 2 <= d ∧ d < n := by
    apply Classical.byContradiction
    intro hno
    apply hcomp
    refine ⟨hn, fun d hd => ?_⟩
    by_cases h1 : d = 1
    · exact Or.inl h1
    · by_cases hself : d = n
      · exact Or.inr hself
      · have hpos : 1 <= d := Nat.pos_of_dvd_of_pos hd (by omega)
        have hle : d <= n := Nat.le_of_dvd (by omega) hd
        exact absurd ⟨d, hd, by omega, by omega⟩ hno
  -- Find smallest divisor `>= 2` by strong induction on `d`.
  have hmin : ∀ k, (∃ d, d ∣ n ∧ 2 <= d ∧ d < n ∧ d = k) ->
      ∃ p, IsPrime p ∧ p ∣ n ∧ p * p <= n := by
    intro k hk
    induction k using Nat.strongRecOn with
    | ind k ih =>
      rcases hk with ⟨d, hd, hd2, hdlt, rfl⟩
      by_cases hsmall : d * d <= n
      · -- Either `d` is prime, or `d` has a proper divisor `e` which also satisfies `e * e <= n`.
        by_cases hdp : IsPrime d
        · exact ⟨d, hdp, hd, hsmall⟩
        · have hex_e : ∃ e, e ∣ d ∧ 2 <= e ∧ e < d := by
            apply Classical.byContradiction
            intro hno
            apply hdp
            refine ⟨hd2, fun e he => ?_⟩
            by_cases h1 : e = 1
            · exact Or.inl h1
            · by_cases hself : e = d
              · exact Or.inr hself
              · have := Nat.pos_of_dvd_of_pos he (by omega)
                have := Nat.le_of_dvd (by omega) he
                exact absurd ⟨e, he, by omega, by omega⟩ hno
          rcases hex_e with ⟨e, hed, he2, helt⟩
          exact ih e helt ⟨e, Nat.dvd_trans hed hd, he2, by omega, rfl⟩
      · rcases hd with ⟨q, hq⟩
        have hq2 : 2 <= q := by
          by_cases h0 : q = 0
          · rw [h0] at hq; simp at hq; omega
          · by_cases h1 : q = 1
            · rw [h1] at hq; simp at hq; omega
            · omega
        have hq_lt_d : q < d := by
          by_cases hle : d <= q
          · have : d * d <= d * q := Nat.mul_le_mul_left d hle
            omega
          · omega
        exact ih q hq_lt_d ⟨q, ⟨d, by rw [Nat.mul_comm]; exact hq⟩, hq2, by omega, rfl⟩
  rcases hex with ⟨d, hd, hd2, hdlt⟩
  exact hmin d ⟨d, hd, hd2, hdlt, rfl⟩

/-- Exact formula `phi (p^2) = p^2 - p` for any prime `p`. -/
theorem phi_prime_sq {p : Nat} (hp : IsPrime p) : phi (p * p) = p * p - p := by
  have hcount : ∀ k, k <= p * p -> phiAux (p * p) k + k / p = k := by
    intro k hk
    induction k with
    | zero => simp [phiAux]
    | succ k ih =>
      simp only [phiAux]
      have hih := ih (by omega)
      by_cases hdiv : p ∣ k + 1
      · have hgcd : Nat.gcd (p * p) (k + 1) ≠ 1 := by
          intro h1
          have : p ∣ Nat.gcd (p * p) (k + 1) := Nat.dvd_gcd (Nat.dvd_mul_right p p) hdiv
          rw [h1] at this
          have := Nat.le_of_dvd (by decide : 0 < 1) this
          have := hp.1; omega
        have hinc : (k + 1) / p = k / p + 1 := by
          rcases hdiv with ⟨t, ht⟩
          have ht1 : 1 <= t := by by_cases h0 : t = 0; rw [h0] at ht; simp at ht; omega
          have hk_eq : k = p * (t - 1) + (p - 1) := by
            have : p * t = p * (t - 1) + p := by
              calc p * t = p * ((t - 1) + 1) := by rw [Nat.sub_add_cancel ht1]
                _ = p * (t - 1) + p := by rw [Nat.mul_add, Nat.mul_one]
            have hp_ge2 : 2 <= p := hp.1
            omega
          have h1 : (k + 1) / p = t := by
            rw [ht, Nat.mul_div_right t (by have := hp.1; omega)]
          have h2 : k / p = t - 1 := by
            rw [hk_eq, Nat.mul_add_div (by have := hp.1; omega),
              Nat.div_eq_of_lt (by have := hp.1; omega : p - 1 < p), Nat.add_zero]
          omega
        simp only [hgcd, ite_false]; omega
      · have hgcd : Nat.gcd (p * p) (k + 1) = 1 := by
          by_cases h1 : Nat.gcd (p * p) (k + 1) = 1
          · exact h1
          · have hpos : 0 < Nat.gcd (p * p) (k + 1) :=
              Nat.gcd_pos_of_pos_left _ (Nat.mul_pos (by have := hp.1; omega) (by have := hp.1; omega))
            have hge2 : 2 <= Nat.gcd (p * p) (k + 1) := by omega
            -- Pick a prime dividing gcd(p*p, k+1); it must equal p, contradicting hdiv!
            have hex_q : ∃ q, IsPrime q ∧ q ∣ Nat.gcd (p * p) (k + 1) := by
              by_cases hgp : IsPrime (Nat.gcd (p * p) (k + 1))
              · exact ⟨_, hgp, Nat.dvd_refl _⟩
              · rcases exists_small_prime_dvd hge2 hgp with ⟨q, hq, hqd, _⟩
                exact ⟨q, hq, hqd⟩
            rcases hex_q with ⟨q, hq, hqg⟩
            have hqp2 : q ∣ p * p := Nat.dvd_trans hqg (Nat.gcd_dvd_left _ _)
            have hqk : q ∣ k + 1 := Nat.dvd_trans hqg (Nat.gcd_dvd_right _ _)
            have hqp : q ∣ p := by
              have hcop_or : q ∣ p ∨ Nat.gcd q p = 1 := by
                rcases hq.2 _ (Nat.gcd_dvd_left q p) with h1' | h2'
                · exact Or.inr h1'
                · exact Or.inl (h2' ▸ Nat.gcd_dvd_right q p)
              rcases hcop_or with ha | hc
              · exact ha
              · exact Nat.Coprime.dvd_of_dvd_mul_left hc hqp2
            rcases hp.2 q hqp with hq1 | hqeq
            · have := hq.1; omega
            · rw [hqeq] at hqk; exact absurd hqk hdiv
        have hsame : (k + 1) / p = k / p := by
          have hmod : (k + 1) % p ≠ 0 := fun h => hdiv (Nat.dvd_of_mod_eq_zero h)
          have h1 : k + 1 = p * ((k + 1) / p) + (k + 1) % p := (Nat.div_add_mod (k + 1) p).symm
          have hk_eq : k = p * ((k + 1) / p) + ((k + 1) % p - 1) := by omega
          have hlt : (k + 1) % p - 1 < p := by
            have := Nat.mod_lt (k + 1) (by have := hp.1; omega : 0 < p); omega
          symm
          conv => lhs; rw [hk_eq]
          rw [Nat.mul_add_div (by have := hp.1; omega), Nat.div_eq_of_lt hlt, Nat.add_zero]
        simp only [hgcd, ite_true]; omega
  have h := hcount (p * p) (Nat.le_refl _)
  rw [Nat.mul_div_right p (by have := hp.1; omega)] at h
  change phiAux (p * p) (p * p) = p * p - p
  omega

/-! ### Section 2: Stopping time `stopTime` and `F(n) <= 2 * sqrt(n)` -/

def stopTimeAux : Nat -> Nat -> Nat
  | 0, _ => 0
  | fuel + 1, n =>
    if n <= 1 || isPrimeBool n then 0
    else 1 + stopTimeAux fuel (phi n + 1)

def stopTime (n : Nat) : Nat := stopTimeAux n n

theorem stopTimeAux_eq_of_le {n fuel1 fuel2 : Nat}
    (h1 : n <= fuel1) (h2 : n <= fuel2) :
    stopTimeAux fuel1 n = stopTimeAux fuel2 n := by
  induction n using Nat.strongRecOn generalizing fuel1 fuel2 with
  | ind n ih =>
    cases fuel1 with
    | zero =>
      have : n = 0 := by omega
      subst this
      cases fuel2 <;> rfl
    | succ f1 =>
      cases fuel2 with
      | zero =>
        have : n = 0 := by omega
        subst this; rfl
      | succ f2 =>
        simp only [stopTimeAux]
        by_cases hbase : (n <= 1 || isPrimeBool n) = true
        · simp [hbase]
        · simp only [hbase]
          have hn2 : 2 <= n := by
            by_cases h : n <= 1
            · simp [h] at hbase
            · omega
          have hlt : phi n + 1 <= n := Nat.succ_le_of_lt (phi_lt_self hn2)
          have hstrict : phi n + 1 < n := by
            have hnp : ¬ IsPrime n := fun hp => by
              have : isPrimeBool n = true := isPrimeBool_complete hp
              simp [this] at hbase
            rcases exists_small_prime_dvd hn2 hnp with ⟨p, hp, hpn, hp2⟩
            have hpa := phi_add_div_le hp.1 hpn
            have hq2 : 2 <= n / p := by
              rcases hpn with ⟨q, hq⟩
              have hq_eq : n / p = q := by rw [hq, Nat.mul_div_right q (by have := hp.1; omega)]
              rw [hq_eq]
              have hp2' : p * p <= p * q := by rw [<- hq]; exact hp2
              have hp_le_q : p <= q := Nat.le_of_mul_le_mul_left hp2' (by have := hp.1; omega)
              have := hp.1; omega
            omega
          have heq := ih (phi n + 1) hstrict (fuel1 := f1) (fuel2 := f2) (by omega) (by omega)
          simp [heq]

theorem stopTime_step {n : Nat} (hn : 2 <= n) (hnp : ¬ IsPrime n) :
    stopTime n = 1 + stopTime (phi n + 1) := by
  have hnb : isPrimeBool n = false := by
    cases h : isPrimeBool n with
    | false => rfl
    | true => exact absurd (isPrimeBool_sound h) hnp
  change stopTimeAux n n = 1 + stopTimeAux (phi n + 1) (phi n + 1)
  have hn_eq : n = (n - 1) + 1 := by omega
  conv => lhs; arg 1; rw [hn_eq]
  conv => lhs; simp only [stopTimeAux]
  have hcond : (n <= 1 || isPrimeBool n) = false := by
    have : ¬ n <= 1 := by omega
    simp [this, hnb]
  simp only [hcond]
  have hstrict : phi n + 1 < n := by
    rcases exists_small_prime_dvd hn hnp with ⟨p, hp, hpn, hp2⟩
    have hpa := phi_add_div_le hp.1 hpn
    rcases hpn with ⟨q, hq⟩
    have hq_eq : n / p = q := by rw [hq, Nat.mul_div_right q (by have := hp.1; omega)]
    rw [hq_eq] at hpa
    have hp_le_q : p <= q := Nat.le_of_mul_le_mul_left (by rw [<- hq]; exact hp2) (by have := hp.1; omega)
    have := hp.1; omega
  have heq := stopTimeAux_eq_of_le (n := phi n + 1) (fuel1 := n - 1) (fuel2 := phi n + 1)
    (by omega) (Nat.le_refl _)
  simp [heq]

theorem stopTime_zero_of_prime {n : Nat} (hp : IsPrime n) : stopTime n = 0 := by
  unfold stopTime
  have hpb : isPrimeBool n = true := isPrimeBool_complete hp
  have : n = (n - 1) + 1 := by have := hp.1; omega
  conv => lhs; arg 1; rw [this]
  simp [stopTimeAux, hpb]


/-! ### Section 3: Two-factor totient upper bound & `F(n) <= sqrt(n)` -/

/-- If `d1, d2 >= 2` are coprime divisors of `n = d1 * d2`, then at least
`d1 + d2 - 1` integers in `[1, n]` share a factor > 1 with `n`, so
`phi n + d1 + d2 - 1 <= n`. -/
theorem phi_add_two_factors_le {n p q : Nat}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hcop : Nat.gcd p q = 1) (heq : n = p * q) :
    phi n + p + q - 1 ≤ n := by
  have hp_pos : 0 < p := by omega
  have hq_pos : 0 < q := by omega
  have hcnt : ∀ k : Nat, k ≤ n →
      phiAux n k + k / p + k / q - (if k = n then 1 else 0) ≤ k := by
    intro k hk
    induction k with
    | zero =>
      simp [phiAux]
    | succ k ih =>
      have ih' := ih (by omega)
      have hk1_ne_n_or : k < n := by omega
      have hdiv_p : (k + 1) / p = k / p + (if p ∣ k + 1 then 1 else 0) := by
        by_cases hd : p ∣ k + 1
        · rcases hd with ⟨c, hc⟩
          have hc_pos : 1 ≤ c := by
            by_cases h0 : c = 0
            · subst h0; omega
            · omega
          have hk_eq : k = p * (c - 1) + (p - 1) := by
            have hpc : p * c = p * (c - 1) + p := by
              calc p * c = p * ((c - 1) + 1) := by rw [show (c - 1) + 1 = c by omega]
                _ = p * (c - 1) + p := by rw [Nat.mul_add, Nat.mul_one]
            omega
          have h1 : (k + 1) / p = c := by rw [hc, Nat.mul_div_right c hp_pos]
          have h2 : k / p = c - 1 := by
            rw [hk_eq, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
          simp [h1, h2, show p ∣ k + 1 from ⟨c, hc⟩]; omega
        · have hmod_pos : 0 < (k + 1) % p := by
            apply Nat.pos_of_ne_zero
            intro h0
            exact hd (Nat.dvd_of_mod_eq_zero h0)
          have hmod_lt : (k + 1) % p < p := Nat.mod_lt (k + 1) hp_pos
          have hk_eq : k = p * ((k + 1) / p) + ((k + 1) % p - 1) := by
            have h := Nat.div_add_mod (k + 1) p
            omega
          have h2 : k / p = (k + 1) / p := by
            have hlt : (k + 1) % p - 1 < p := by omega
            symm
            calc (k + 1) / p
                = (k + 1) / p + 0 := (Nat.add_zero _).symm
              _ = (k + 1) / p + ((k + 1) % p - 1) / p := by rw [Nat.div_eq_of_lt hlt]
              _ = (p * ((k + 1) / p) + ((k + 1) % p - 1)) / p := (Nat.mul_add_div hp_pos _ _).symm
              _ = k / p := by rw [← hk_eq]
          simp [hd, h2]
      have hdiv_q : (k + 1) / q = k / q + (if q ∣ k + 1 then 1 else 0) := by
        by_cases hd : q ∣ k + 1
        · rcases hd with ⟨c, hc⟩
          have hc_pos : 1 ≤ c := by
            by_cases h0 : c = 0
            · subst h0; omega
            · omega
          have hk_eq : k = q * (c - 1) + (q - 1) := by
            have hqc : q * c = q * (c - 1) + q := by
              calc q * c = q * ((c - 1) + 1) := by rw [show (c - 1) + 1 = c by omega]
                _ = q * (c - 1) + q := by rw [Nat.mul_add, Nat.mul_one]
            omega
          have h1 : (k + 1) / q = c := by rw [hc, Nat.mul_div_right c hq_pos]
          have h2 : k / q = c - 1 := by
            rw [hk_eq, Nat.mul_add_div hq_pos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
          simp [h1, h2, show q ∣ k + 1 from ⟨c, hc⟩]; omega
        · have hmod_pos : 0 < (k + 1) % q := by
            apply Nat.pos_of_ne_zero
            intro h0
            exact hd (Nat.dvd_of_mod_eq_zero h0)
          have hmod_lt : (k + 1) % q < q := Nat.mod_lt (k + 1) hq_pos
          have hk_eq : k = q * ((k + 1) / q) + ((k + 1) % q - 1) := by
            have h := Nat.div_add_mod (k + 1) q
            omega
          have h2 : k / q = (k + 1) / q := by
            have hlt : (k + 1) % q - 1 < q := by omega
            symm
            calc (k + 1) / q
                = (k + 1) / q + 0 := (Nat.add_zero _).symm
              _ = (k + 1) / q + ((k + 1) % q - 1) / q := by rw [Nat.div_eq_of_lt hlt]
              _ = (q * ((k + 1) / q) + ((k + 1) % q - 1)) / q := (Nat.mul_add_div hq_pos _ _).symm
              _ = k / q := by rw [← hk_eq]
          simp [hd, h2]
      have hne_k : ¬ (k = n) := by omega
      simp only [hne_k, ite_false, Nat.sub_zero] at ih'
      simp only [phiAux, Nat.gcd_comm n (k + 1)]
      by_cases hdp : p ∣ k + 1
      · have hnot_cop : ¬ (Nat.gcd (k + 1) n = 1) := by
          intro hg
          have hpn : p ∣ n := ⟨q, heq⟩
          have hd_g : p ∣ Nat.gcd (k + 1) n := Nat.dvd_gcd hdp hpn
          rw [hg] at hd_g
          have := Nat.le_of_dvd (by omega) hd_g
          omega
        simp only [hnot_cop, ite_false]
        by_cases hdq : q ∣ k + 1
        · have hboth : n ∣ k + 1 := by
            rw [heq]
            exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hdp hdq
          have hk1_eq_n : k + 1 = n := by
            have h1 := Nat.le_of_dvd (by omega) hboth
            omega
          simp only [hdp, hdq, ite_true] at hdiv_p hdiv_q
          simp only [hk1_eq_n, ite_true]
          have hpos_sum : 1 ≤ n / p + n / q := by
            rw [heq, Nat.mul_div_right q hp_pos, Nat.mul_div_left p hq_pos]
            omega
          have hsum_le : phiAux n k + (k + 1) / p + (k + 1) / q ≤ k + 2 := by
            rw [hdiv_p, hdiv_q]; omega
          rw [hk1_eq_n] at hsum_le
          omega
        · have hne_n : k + 1 ≠ n := fun h => hdq (h ▸ ⟨p, by rw [heq, Nat.mul_comm]⟩)
          simp only [hdp, hdq, ite_true, ite_false] at hdiv_p hdiv_q
          simp only [hne_n, ite_false, Nat.sub_zero]
          omega
      · have hne_n : k + 1 ≠ n := fun h => hdp (h ▸ ⟨q, heq⟩)
        simp only [hne_n, ite_false, Nat.sub_zero]
        by_cases hdq : q ∣ k + 1
        · have hnot_cop : ¬ (Nat.gcd (k + 1) n = 1) := by
            intro hg
            have hqn : q ∣ n := ⟨p, by rw [heq, Nat.mul_comm]⟩
            have hd_g : q ∣ Nat.gcd (k + 1) n := Nat.dvd_gcd hdq hqn
            rw [hg] at hd_g
            have := Nat.le_of_dvd (by omega) hd_g
            omega
          simp only [hnot_cop, ite_false]
          simp only [hdp, hdq, ite_true, ite_false] at hdiv_p hdiv_q
          omega
        · simp only [hdp, hdq, ite_false, Nat.add_zero] at hdiv_p hdiv_q
          by_cases hcop_k : Nat.gcd (k + 1) n = 1
          · simp only [hcop_k, ite_true]; omega
          · simp only [hcop_k, ite_false]; omega
  have h := hcnt n (Nat.le_refl n)
  have hnp : n / p = q := by rw [heq, Nat.mul_div_right q hp_pos]
  have hnq : n / q = p := by rw [heq, Nat.mul_div_left p hq_pos]
  rw [hnp, hnq] at h
  simp only [ite_true] at h
  change phiAux n n + p + q - 1 ≤ n
  omega

/-- Elementary helper: for any `a, b`, `a * a <= b` implies `a <= Nat.sqrt b`. -/
private theorem le_sqrt_of_sq_le {a b : Nat} (h : a * a ≤ b) : a ≤ Nat.sqrt b := by
  apply Nat.le_of_not_gt
  intro hgt
  have hsq : (Nat.sqrt b + 1) * (Nat.sqrt b + 1) ≤ a * a := Nat.mul_le_mul hgt hgt
  have hlt : b < (Nat.sqrt b + 1) * (Nat.sqrt b + 1) := Nat.lt_succ_sqrt b
  omega

/-- **Main Theorem (Erdos #409, sharp `sqrt(n)` stopping-time bound):**
    For ALL `n >= 1`:
      `stopTime n * stopTime n <= n`. -/
theorem erdos409_sqrt_tight : ∀ n : Nat, 1 ≤ n → stopTime n * stopTime n ≤ n := by
  intro n hn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hbase : n ≤ 1 ∨ isPrimeBool n = true
    · rcases hbase with hle1 | hpb
      · have : n = 1 := by omega
        subst this; decide
      · have : stopTime n = 0 := stopTime_zero_of_prime (isPrimeBool_sound hpb)
        rw [this]; simp
    · have hn2 : 2 ≤ n := by omega
      have hnp : ¬ IsPrime n := fun hp => hbase (Or.inr (isPrimeBool_complete hp))
      have hstep : stopTime n = 1 + stopTime (phi n + 1) := stopTime_step hn2 hnp
      let m := phi n + 1
      have hstep' : stopTime n = 1 + stopTime m := hstep
      have hm_ge1 : 1 ≤ m := by omega
      have hm_lt : m < n := by
        rcases exists_small_prime_dvd hn2 hnp with ⟨p, hp, hpn, hp2⟩
        have hpa := phi_add_div_le hp.1 hpn
        rcases hpn with ⟨q, hq⟩
        have hq_eq : n / p = q := by rw [hq, Nat.mul_div_right q (by have := hp.1; omega)]
        rw [hq_eq] at hpa
        have hp_le_q : p ≤ q :=
          Nat.le_of_mul_le_mul_left (by rw [← hq]; exact hp2) (by have := hp.1; omega)
        have := hp.1; omega
      -- Case 1: n is even.
      by_cases hev : n % 2 = 0
      · by_cases hsmall : n ≤ 8
        · have : n = 4 ∨ n = 6 ∨ n = 8 := by
            by_cases h2 : n = 2
            · subst h2; exact absurd ⟨by decide, fun d hd => by
                have := Nat.le_of_dvd (by decide : 0 < 2) hd
                rcases hd with ⟨c, hc⟩
                by_cases h0 : d = 0; · subst h0; omega
                by_cases h1 : d = 1; · left; exact h1
                right; omega⟩ hnp
            · omega
          rcases this with rfl | rfl | rfl
          · have : stopTime 4 = 1 := by decide
            rw [this]; omega
          · have : stopTime 6 = 1 := by decide
            rw [this]; omega
          · have : stopTime 8 = 1 := by decide
            rw [this]; omega
        · -- Even n >= 10: handle 10, 12, 14 directly, then k = Nat.sqrt n >= 4.
          by_cases h1014 : n ≤ 14
          · have : n = 10 ∨ n = 12 ∨ n = 14 := by omega
            rcases this with rfl | rfl | rfl
            · have : stopTime 10 = 1 := by decide
              rw [this]; omega
            · have : stopTime 12 = 1 := by decide
              rw [this]; omega
            · have : stopTime 14 = 1 := by decide
              rw [this]; omega
          · have h2dvd : 2 ∣ n := Nat.dvd_of_mod_eq_zero hev
            have hpa := phi_add_div_le (by decide : 2 ≤ 2) h2dvd
            have hm_le : m ≤ n / 2 + 1 := by omega
            let k := Nat.sqrt n
            have hk_ge4 : 4 ≤ k := le_sqrt_of_sq_le (by omega)
            have hk_sq : k * k ≤ n := Nat.sqrt_le n
            have hk_lt : n < (k + 1) * (k + 1) := Nat.lt_succ_sqrt n
            have hksq_eq : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
              rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
            have hm_lt_k2 : m < k * k := by
              have h4 : 4 * k ≤ k * k := Nat.mul_le_mul_right k hk_ge4
              omega
            have hih := ih m hm_lt hm_ge1
            have hfm_le : stopTime m ≤ k - 1 := by
              apply Nat.le_of_not_gt
              intro hgt
              have hk_le : k ≤ stopTime m := by omega
              have : k * k ≤ stopTime m * stopTime m := Nat.mul_le_mul hk_le hk_le
              omega
            have hfn_le : stopTime n ≤ k := by
              have hk_pos : 1 ≤ k := le_sqrt_of_sq_le (by omega)
              rw [hstep']; omega
            exact Nat.le_trans (Nat.mul_le_mul hfn_le hfn_le) hk_sq
      -- Case 2: n is odd composite.
      · rcases exists_small_prime_dvd hn2 hnp with ⟨p, hp, hpn, hp2⟩
        rcases hpn with ⟨q, hq⟩
        have hp_ge3 : 3 ≤ p := by
          have := hp.1
          by_cases h2 : p = 2
          · subst h2
            have h0 : n % 2 = 0 := by rw [hq]; exact Nat.mul_mod_right 2 q
            omega
          · omega
        have hp_pos : 0 < p := by omega
        have hp_le_q : p ≤ q := Nat.le_of_mul_le_mul_left (by rw [← hq]; exact hp2) hp_pos
        have hp_odd : p % 2 = 1 := by
          by_cases h0 : p % 2 = 0
          · have : n % 2 = 0 := by rw [hq, Nat.mul_mod, h0]; omega
            omega
          · omega
        have hq_odd : q % 2 = 1 := by
          have hmod : n % 2 = (p % 2) * (q % 2) % 2 := by rw [hq, Nat.mul_mod]
          rw [hp_odd] at hmod
          omega
        -- Subcase 2a: p = q (odd prime square n = p^2).
        by_cases hpq : p = q
        · subst hpq
          have hn_eq : n = p * p := hq
          have hphi_p2 : phi (p * p) = p * p - p := phi_prime_sq hp
          have hm_eq : m = p * p - p + 1 := by dsimp [m]; rw [hn_eq, hphi_p2]
          by_cases hm_pr : isPrimeBool m = true
          · have hfm0 : stopTime m = 0 := stopTime_zero_of_prime (isPrimeBool_sound hm_pr)
            rw [hstep', hfm0, hn_eq]
            have : 1 ≤ p := by omega
            exact Nat.mul_le_mul this this
          · have hm_ge2 : 2 ≤ m := by
              have : 9 ≤ p * p := Nat.mul_le_mul hp_ge3 hp_ge3
              have : 2 * p ≤ p * p := Nat.mul_le_mul_right p (by omega)
              omega
            have hm_np : ¬ IsPrime m := fun hpr => hm_pr (isPrimeBool_complete hpr)
            rcases exists_small_prime_dvd hm_ge2 hm_np with ⟨r, hr, hrm, hr2⟩
            rcases hrm with ⟨s, hs⟩
            have hr_pos : 0 < r := by have := hr.1; omega
            have hr_le_s : r ≤ s := Nat.le_of_mul_le_mul_left (by rw [← hs]; exact hr2) hr_pos
            have hr_ge3 : 3 ≤ r := by
              have := hr.1
              by_cases h2 : r = 2
              · subst h2
                have hm_odd : m % 2 = 1 := by
                  have hsq_odd : (p * p) % 2 = 1 := by rw [Nat.mul_mod, hp_odd]
                  omega
                have : m % 2 = 0 := by rw [hs]; exact Nat.mul_mod_right 2 s
                omega
              · omega
            have hp_ndvd_m : ¬ (p ∣ m) := by
              intro hpm
              have hp_dvd_p2 : p ∣ p * p - p := ⟨p - 1, by
                rw [Nat.mul_sub_left_distrib, Nat.mul_one]⟩
              have hp_dvd_1 : p ∣ 1 := by
                have hsub : m - (p * p - p) = 1 := by omega
                rw [← hsub]
                exact Nat.dvd_sub hpm hp_dvd_p2
              have := Nat.le_of_dvd (by omega) hp_dvd_1
              omega
            have hs_ne_p : s ≠ p := by
              intro hsp; subst hsp; exact hp_ndvd_m ⟨r, by rw [hs, Nat.mul_comm]⟩
            have hs_ge_p1 : p + 1 ≤ s := by
              have hm_gt : (p - 1) * (p - 1) < m := by
                have hsq : (p - 1) * (p - 1) + 2 * (p - 1) + 1 = p * p := by
                  calc (p - 1) * (p - 1) + 2 * (p - 1) + 1
                      = (p - 1) * (p - 1) + (p - 1) + ((p - 1) + 1) := by omega
                    _ = ((p - 1) + 1) * ((p - 1) + 1) := by
                          rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
                    _ = p * p := by rw [show (p - 1) + 1 = p by omega]
                omega
              have hs_ge_p : p ≤ s := by
                apply Nat.le_of_not_gt
                intro hlt
                have hss : r * s ≤ s * s := Nat.mul_le_mul_right s hr_le_s
                have hsp : s * s ≤ (p - 1) * (p - 1) :=
                  Nat.mul_le_mul (by omega) (by omega)
                omega
              omega
            -- 2nd step: m' = phi m + 1 < (p - 1)^2.
            let m' := phi m + 1
            have hstep2 : stopTime m = 1 + stopTime m' := stopTime_step hm_ge2 hm_np
            have hm'_lt_sq : m' < (p - 1) * (p - 1) := by
              by_cases hrs_cop : Nat.gcd r s = 1
              · have h2f := phi_add_two_factors_le hr.1 (by omega : 2 ≤ s) hrs_cop hs
                have hsq_p1 : (p - 1) * (p - 1) + 2 * p - 1 = p * p := by
                  calc (p - 1) * (p - 1) + 2 * p - 1
                      = (p - 1) * (p - 1) + 2 * (p - 1) + 1 := by omega
                    _ = ((p - 1) + 1) * ((p - 1) + 1) := by
                          rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
                    _ = p * p := by rw [show (p - 1) + 1 = p by omega]
                omega
              · -- r divides s (since r is prime), so s = r * t >= 3 * r, and
                -- phi m <= m - s; wait: since r | s and r >= 3, s >= 3 * r.
                -- For s >= p + 1: m - s + 1 <= p^2 - 2p + 1 = (p - 1)^2.
                -- Even sharper: if r | s, m = r^2 * t. If t = 1 then m = r^2,
                -- r = s >= p + 1 => m = r^2 > p^2, impossible!
                -- So t >= 3 (odd), hence s = r * t >= 3 * r, and m' <= m - s + 1.
                -- We need s >= p + 2, which holds since s = r * t >= 3 * r and
                -- if s = p + 1 then m = r * (p + 1) < p^2 - p + 1 => r <= p - 2.
                -- Actually r | m and r | s gives gcd(r, s) = r >= 3, so r = s is impossible
                -- (m < p^2), hence s >= r + 2, and if s = p + 1 then p + 1 is even (odd p!),
                -- contradicting m odd! So s >= p + 2 ALWAYS!
                have hm_odd : m % 2 = 1 := by
                  have hsq_odd : (p * p) % 2 = 1 := by rw [Nat.mul_mod, hp_odd]
                  have hp_le_p2 : p ≤ p * p := Nat.le_mul_of_pos_left p hp_pos
                  have hsub_even : (p * p - p) % 2 = 0 := by omega
                  omega
                have hmod : m % 2 = (r % 2) * (s % 2) % 2 := by rw [hs, Nat.mul_mod]
                have hs_odd : s % 2 = 1 := by
                  by_cases h0 : s % 2 = 0
                  · rw [h0] at hmod; omega
                  · omega
                have hs_ge_p2 : p + 2 ≤ s := by
                  have : (p + 1) % 2 = 0 := by omega
                  omega
                have hpa := phi_add_div_le hr.1 ⟨s, hs⟩
                have hs_eq : m / r = s := by rw [hs, Nat.mul_div_right s hr_pos]
                rw [hs_eq] at hpa
                have hsq_p1 : (p - 1) * (p - 1) + 2 * p - 1 = p * p := by
                  calc (p - 1) * (p - 1) + 2 * p - 1
                      = (p - 1) * (p - 1) + 2 * (p - 1) + 1 := by omega
                    _ = ((p - 1) + 1) * ((p - 1) + 1) := by
                          rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
                    _ = p * p := by rw [show (p - 1) + 1 = p by omega]
                omega
            have hm'_lt_n : m' < n := by
              have : (p - 1) * (p - 1) ≤ p * p := Nat.mul_le_mul (by omega) (by omega)
              omega
            have hih' := ih m' hm'_lt_n (by omega)
            have hfm'_le : stopTime m' ≤ p - 2 := by
              apply Nat.le_of_not_gt
              intro hgt
              have hle : p - 1 ≤ stopTime m' := by omega
              have : (p - 1) * (p - 1) ≤ stopTime m' * stopTime m' :=
                Nat.mul_le_mul hle hle
              omega
            have hfn_le : stopTime n ≤ p := by rw [hstep', hstep2]; omega
            have hsq : stopTime n * stopTime n ≤ p * p := Nat.mul_le_mul hfn_le hfn_le
            rwa [← hn_eq] at hsq
        -- Subcase 2b: q = p + 2 (twin primes!).
        · by_cases htwin : q = p + 2
          · subst htwin
            have hn_eq : n = p * (p + 2) := hq
            by_cases hp_small : p ≤ 13
            · by_cases h3n : 3 ∣ n
              · by_cases h3 : p = 3
                · subst h3
                  have h15 : n = 15 := hn_eq
                  have hst15 : stopTime 15 = 2 := by decide
                  rw [h15, hst15]; omega
                · -- p in {7, 9, 13}, p >= 5 and 3 | n: m <= n - n/3 + 1 < p^2.
                  have hp_ge5 : 5 ≤ p := by omega
                  have hpa3 := phi_add_div_le (by decide : 2 ≤ 3) h3n
                  have h3div : 3 * (n / 3) = n := by
                    rcases h3n with ⟨c, hc⟩
                    rw [hc, Nat.mul_div_right c (by decide : 0 < 3)]
                  have hm_lt_p2 : m < p * p := by
                    have hmul : p * (p + 2) = p * p + 2 * p := by
                      rw [Nat.mul_add, Nat.mul_comm p 2]
                    have h5p : 5 * p ≤ p * p := Nat.mul_le_mul_right p hp_ge5
                    omega
                  have hih := ih m hm_lt hm_ge1
                  have hfm_le : stopTime m ≤ p - 1 := by
                    apply Nat.le_of_not_gt
                    intro hgt
                    have hle : p ≤ stopTime m := by omega
                    have : p * p ≤ stopTime m * stopTime m := Nat.mul_le_mul hle hle
                    omega
                  have hfn_le : stopTime n ≤ p := by rw [hstep']; omega
                  have hp2_le : p * p ≤ n := by rw [hn_eq]; exact Nat.mul_le_mul_left p (by omega)
                  exact Nat.le_trans (Nat.mul_le_mul hfn_le hfn_le) hp2_le
              · -- ¬ (3 | n) and p <= 13 odd: p = 5 or p = 11.
                have : p = 5 ∨ p = 11 := by
                  have h3_ndvd_p : p % 3 ≠ 0 := fun h0 => h3n (by
                    rcases Nat.dvd_of_mod_eq_zero h0 with ⟨c, hc⟩
                    exact ⟨c * (p + 2), by rw [hn_eq, hc, Nat.mul_assoc]⟩)
                  have h3_ndvd_p2 : (p + 2) % 3 ≠ 0 := fun h0 => h3n (by
                    rcases Nat.dvd_of_mod_eq_zero h0 with ⟨c, hc⟩
                    exact ⟨p * c, by rw [hn_eq, hc, Nat.mul_left_comm]⟩)
                  have hp_ne9 : p ≠ 9 := by
                    intro h9; subst h9; exact absurd (hp.2 3 (by decide)) (by omega)
                  have hp_ne3 : p ≠ 3 := fun h => h3_ndvd_p (by omega)
                  have hp_ne7 : p ≠ 7 := fun h => h3_ndvd_p2 (by omega)
                  have hp_ne13 : p ≠ 13 := fun h => h3_ndvd_p2 (by omega)
                  omega
                rcases this with rfl | rfl
                · have h35 : n = 35 := hn_eq
                  have hst35 : stopTime 35 = 3 := by decide
                  rw [h35, hst35]; omega
                · have h143 : n = 143 := hn_eq
                  -- 143 = 11 * 13: phi(143) = 120, m = 121 = 11^2 < 143,
                  -- so by 2-step + IH: F(143) = 1 + F(121) <= 1 + sqrt(121)?
                  -- Direct bound via phi_add_two_factors_le + 2nd step:
                  -- m = 121, m2 = phi(121) + 1 = 111, 3 | 111 -> m3 <= 75 <= 81 = 9^2 -> F(143) <= 11!
                  have hst143 : stopTime 143 ≤ 11 := by
                    have hcop11 : Nat.gcd 11 13 = 1 := by decide
                    have h2f := phi_add_two_factors_le (by decide) (by decide) hcop11 (rfl : 143 = 11 * 13)
                    have hm_le : phi 143 + 1 ≤ 121 := by omega
                    have hs1 : stopTime 143 = 1 + stopTime (phi 143 + 1) :=
                      stopTime_step (by omega) (fun hpr => by
                        rcases hpr.2 11 ⟨13, rfl⟩ with h1 | h2 <;> omega)
                    by_cases hlt121 : phi 143 + 1 < 121
                    · have hi := ih (phi 143 + 1) (by omega) (by omega)
                      have hf : stopTime (phi 143 + 1) ≤ 10 := by
                        apply Nat.le_of_not_gt; intro hg
                        have : 11 * 11 ≤ stopTime (phi 143 + 1) * stopTime (phi 143 + 1) :=
                          Nat.mul_le_mul (by omega) (by omega)
                        omega
                      omega
                    · have heq121 : phi 143 + 1 = 121 := by omega
                      have h121 : phi 121 = 110 := by
                        have := phi_prime_sq (isPrimeBool_sound (by decide : isPrimeBool 11 = true))
                        exact this
                      have hs2 : stopTime 121 = 1 + stopTime 111 := by
                        rw [stopTime_step (by omega) (fun hpr => by
                          rcases hpr.2 11 ⟨11, rfl⟩ with h1 | h2 <;> omega), h121]
                      have hpa3 := phi_add_div_le (by decide : 2 ≤ 3) (⟨37, rfl⟩ : 3 ∣ 111)
                      have h111_lt : phi 111 + 1 ≤ 75 := by omega
                      have hs3 : stopTime 111 = 1 + stopTime (phi 111 + 1) :=
                        stopTime_step (by omega) (fun hpr => by
                          rcases hpr.2 3 ⟨37, rfl⟩ with h1 | h2 <;> omega)
                      have hi3 := ih (phi 111 + 1) (by omega) (by omega)
                      have hf3 : stopTime (phi 111 + 1) ≤ 8 := by
                        apply Nat.le_of_not_gt; intro hg
                        have h9 : 9 * 9 ≤ stopTime (phi 111 + 1) * stopTime (phi 111 + 1) :=
                          Nat.mul_le_mul (show 9 ≤ stopTime (phi 111 + 1) by omega)
                                         (show 9 ≤ stopTime (phi 111 + 1) by omega)
                        omega
                      rw [hs1, heq121, hs2, hs3]
                      omega
                  rw [h143]
                  exact Nat.le_trans (Nat.mul_le_mul hst143 hst143) (by decide : 11 * 11 ≤ 143)
            · -- p >= 17: if 3 | n then 1-step gives m < p^2; else p % 3 = 2 and 3-step gives F(n) <= p.
              by_cases h3n : 3 ∣ n
              · have hpa3 := phi_add_div_le (by decide : 2 ≤ 3) h3n
                have h3div : 3 * (n / 3) = n := by
                  rcases h3n with ⟨c, hc⟩
                  rw [hc, Nat.mul_div_right c (by decide : 0 < 3)]
                have hm_lt_p2 : m < p * p := by
                  have hmul : p * (p + 2) = p * p + 2 * p := by
                    rw [Nat.mul_add, Nat.mul_comm p 2]
                  have h5p : 5 * p ≤ p * p := Nat.mul_le_mul_right p (by omega)
                  omega
                have hih := ih m hm_lt hm_ge1
                have hfm_le : stopTime m ≤ p - 1 := by
                  apply Nat.le_of_not_gt
                  intro hgt
                  have hle : p ≤ stopTime m := by omega
                  have : p * p ≤ stopTime m * stopTime m := Nat.mul_le_mul hle hle
                  omega
                have hfn_le : stopTime n ≤ p := by rw [hstep']; omega
                have hp2_le : p * p ≤ n := by rw [hn_eq]; exact Nat.mul_le_mul_left p (by omega)
                exact Nat.le_trans (Nat.mul_le_mul hfn_le hfn_le) hp2_le
              · have hp_mod3 : p % 3 = 2 := by
                  have h0 : p % 3 ≠ 0 := fun h => h3n (by
                    rcases Nat.dvd_of_mod_eq_zero h with ⟨c, hc⟩
                    exact ⟨c * (p + 2), by rw [hn_eq, hc, Nat.mul_assoc]⟩)
                  have h1 : p % 3 ≠ 1 := fun h => h3n (by
                    have : (p + 2) % 3 = 0 := by omega
                    rcases Nat.dvd_of_mod_eq_zero this with ⟨c, hc⟩
                    exact ⟨p * c, by rw [hn_eq, hc, Nat.mul_left_comm]⟩)
                  omega
                have hcop : Nat.gcd p (p + 2) = 1 := by
                  have hg1 : Nat.gcd p (p + 2) ∣ p := Nat.gcd_dvd_left p (p + 2)
                  have hg2 : Nat.gcd p (p + 2) ∣ p + 2 := Nat.gcd_dvd_right p (p + 2)
                  have hg_sub : Nat.gcd p (p + 2) ∣ (p + 2) - p := Nat.dvd_sub hg2 hg1
                  have hg_le2 : Nat.gcd p (p + 2) ≤ 2 := Nat.le_of_dvd (by decide : 0 < 2) (by
                    simpa using hg_sub)
                  have hg_ne2 : Nat.gcd p (p + 2) ≠ 2 := by
                    intro h2; rw [h2] at hg1
                    rcases hg1 with ⟨c, hc⟩; omega
                  have hg_pos : 0 < Nat.gcd p (p + 2) :=
                    Nat.pos_of_ne_zero (fun h0 => by
                      have := Nat.eq_zero_of_gcd_eq_zero_left h0; omega)
                  omega
                have h2f := phi_add_two_factors_le hp.1 (by omega : 2 ≤ p + 2) hcop hn_eq
                have hm_le_p2 : m ≤ p * p := by
                  have : p * (p + 2) = p * p + 2 * p := by
                    rw [Nat.mul_add, Nat.mul_comm p 2]
                  omega
                by_cases hm_lt_p2 : m < p * p
                · have hih := ih m hm_lt hm_ge1
                  have hfm_le : stopTime m ≤ p - 1 := by
                    apply Nat.le_of_not_gt
                    intro hgt
                    have hle : p ≤ stopTime m := by omega
                    have : p * p ≤ stopTime m * stopTime m := Nat.mul_le_mul hle hle
                    omega
                  have hfn_le : stopTime n ≤ p := by rw [hstep']; omega
                  have hp2_le : p * p ≤ n := by rw [hn_eq]; exact Nat.mul_le_mul_left p (by omega)
                  exact Nat.le_trans (Nat.mul_le_mul hfn_le hfn_le) hp2_le
                · have hm_eq_p2 : m = p * p := by omega
                  let m2 := phi (p * p) + 1
                  have hm2_eq : m2 = p * p - p + 1 := by dsimp [m2]; rw [phi_prime_sq hp]
                  have hstep2 : stopTime m = 1 + stopTime m2 := by
                    rw [hm_eq_p2]
                    exact stopTime_step (by
                      have : 9 ≤ p * p := Nat.mul_le_mul hp_ge3 hp_ge3; omega)
                      (fun hpr => by
                        have hd : p ∣ p * p := ⟨p, rfl⟩
                        rcases hpr.2 p hd with h1 | he
                        · omega
                        · have : 2 * p ≤ p * p := Nat.mul_le_mul_right p (by omega)
                          omega)
                  have h3_dvd_m2 : 3 ∣ m2 := by
                    apply Nat.dvd_of_mod_eq_zero
                    rw [hm2_eq]
                    have hsq_mod : (p * p) % 3 = 1 := by rw [Nat.mul_mod, hp_mod3]
                    have hp_le_p2 : p ≤ p * p := Nat.le_mul_of_pos_left p hp_pos
                    have hsub_mod : (p * p - p) % 3 = 2 := by omega
                    omega
                  have hm2_ge4 : 4 ≤ m2 := by
                    have : 17 * 17 ≤ p * p := Nat.mul_le_mul (by omega) (by omega)
                    have : 2 * p ≤ p * p := Nat.mul_le_mul_right p (by omega)
                    omega
                  have hm2_np : ¬ IsPrime m2 := by
                    intro hpr
                    rcases hpr.2 3 h3_dvd_m2 with h1 | h3
                    · omega
                    · omega
                  let m3 := phi m2 + 1
                  have hstep3 : stopTime m2 = 1 + stopTime m3 := stopTime_step (by omega) hm2_np
                  have hpa3 := phi_add_div_le (by decide : 2 ≤ 3) h3_dvd_m2
                  have hm3_le : m3 ≤ (p - 3) * (p - 3) := by
                    have h3m2 : 3 * (m2 / 3) = m2 := by
                      rcases h3_dvd_m2 with ⟨c, hc⟩
                      rw [hc, Nat.mul_div_right c (by decide : 0 < 3)]
                    have hsq_p3 : (p - 3) * (p - 3) + 6 * p = p * p + 9 := by
                      calc (p - 3) * (p - 3) + 6 * p
                          = (p - 3) * (p - 3) + 6 * (p - 3) + 18 := by omega
                        _ = ((p - 3) + 3) * ((p - 3) + 3) + 9 := by
                              rw [Nat.add_mul, Nat.mul_add, Nat.mul_comm (p - 3) 3]; omega
                        _ = p * p + 9 := by rw [show (p - 3) + 3 = p by omega]
                    have h16p : 16 * p ≤ p * p := Nat.mul_le_mul_right p (by omega)
                    omega
                  have hm3_lt_n : m3 < n := by
                    have : (p - 3) * (p - 3) ≤ p * p := Nat.mul_le_mul (by omega) (by omega)
                    have : p * p ≤ n := by rw [hn_eq]; exact Nat.mul_le_mul_left p (by omega)
                    omega
                  have hih3 := ih m3 hm3_lt_n (by omega)
                  have hfm3_le : stopTime m3 ≤ p - 3 := by
                    apply Nat.le_of_not_gt
                    intro hgt
                    have hle : p - 2 ≤ stopTime m3 := by omega
                    have : (p - 2) * (p - 2) ≤ stopTime m3 * stopTime m3 :=
                      Nat.mul_le_mul hle hle
                    have : (p - 3) * (p - 3) < (p - 2) * (p - 2) :=
                      Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)
                    omega
                  have hfn_le : stopTime n ≤ p := by rw [hstep', hstep2, hstep3]; omega
                  have hp2_le : p * p ≤ n := by rw [hn_eq]; exact Nat.mul_le_mul_left p (by omega)
                  exact Nat.le_trans (Nat.mul_le_mul hfn_le hfn_le) hp2_le
          -- Subcase 2c: p < q and q >= p + 4.
          · have hq_ge_p4 : p + 4 ≤ q := by omega
            let k := Nat.sqrt n
            have hk_sq : k * k ≤ n := Nat.sqrt_le n
            have hk_lt : n < (k + 1) * (k + 1) := Nat.lt_succ_sqrt n
            have hm_lt_k2 : m < k * k := by
              by_cases hcop : Nat.gcd p q = 1
              · have h2f := phi_add_two_factors_le hp.1 (by omega : 2 ≤ q) hcop hq
                have hm_le : m ≤ n - p - q + 2 := by omega
                -- Write q = p + 2 * d with d >= 2.
                let d := (q - p) / 2
                have hq_eq_d : q = p + 2 * d := by omega
                have hd_ge2 : 2 ≤ d := by omega
                have hk_le : k ≤ p + d - 1 := by
                  apply Nat.le_of_not_gt
                  intro hgt
                  have hge : p + d ≤ k := by omega
                  have hsq_ge : (p + d) * (p + d) ≤ k * k := Nat.mul_le_mul hge hge
                  have hpd_gt_n : n < (p + d) * (p + d) := by
                    rw [hq, hq_eq_d]
                    calc p * (p + 2 * d)
                        = p * p + 2 * (p * d) := by
                            rw [Nat.mul_add, Nat.mul_left_comm]
                      _ < p * p + 2 * (p * d) + d * d := by
                            have : 0 < d * d := Nat.mul_pos (by omega) (by omega); omega
                      _ = (p + d) * (p + d) := by
                            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm d p]; omega
                  omega
                by_cases hk_eq : k = p + d - 1
                · have hk2_eq : k * k = p * p + 2 * (p * d) + d * d - 2 * (p + d) + 1 := by
                    rw [hk_eq]
                    have hpd_sq : (p + d) * (p + d) =
                        (p + d - 1) * (p + d - 1) + 2 * (p + d - 1) + 1 := by
                      calc (p + d) * (p + d)
                          = ((p + d - 1) + 1) * ((p + d - 1) + 1) := by
                              rw [show (p + d - 1) + 1 = p + d by omega]
                        _ = (p + d - 1) * (p + d - 1) + 2 * (p + d - 1) + 1 := by
                              rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
                    have hpd_exp : (p + d) * (p + d) = p * p + 2 * (p * d) + d * d := by
                      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm d p]; omega
                    have hpd_sq' : p * p + 2 * (p * d) + d * d =
                        (p + d - 1) * (p + d - 1) + (2 * (p + d - 1) + 1) := by
                      rw [← hpd_exp, hpd_sq, Nat.add_assoc]
                    have hsub_le : 2 * (p + d - 1) + 1 = 2 * (p + d) - 1 := by omega
                    rw [hsub_le] at hpd_sq'
                    have h2pd_le : 2 * (p + d) ≤ p * p + 2 * (p * d) + d * d := by
                      have : 2 * p ≤ p * p := Nat.mul_le_mul_right p (by omega)
                      have : 2 * d ≤ d * d := Nat.mul_le_mul_right d (by omega)
                      omega
                    omega
                  have hn_exp : n = p * p + 2 * (p * d) := by
                    rw [hq, hq_eq_d, Nat.mul_add, Nat.mul_left_comm]
                  have hd2_ge4 : 4 ≤ d * d := Nat.mul_le_mul hd_ge2 hd_ge2
                  omega
                · have hk_le2 : k ≤ p + d - 2 := by omega
                  have hksq_eq : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
                    rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
                  omega
              · -- p | q (since p is prime), so q = p * t with t >= p >= 3.
                have hp_dvd_q : p ∣ q := by
                  have hg1 : Nat.gcd p q ∣ p := Nat.gcd_dvd_left p q
                  rcases hp.2 (Nat.gcd p q) hg1 with h1 | hp_eq
                  · exact absurd h1 hcop
                  · rw [← hp_eq]; exact Nat.gcd_dvd_right p q
                rcases hp_dvd_q with ⟨t, ht⟩
                have ht_ge3 : 3 ≤ t := by
                  have hmod : q % 2 = (p % 2) * (t % 2) % 2 := by rw [ht, Nat.mul_mod]
                  rw [hp_odd] at hmod
                  by_cases ht2 : t ≤ 2
                  · have : t = 0 ∨ t = 1 ∨ t = 2 := by omega
                    rcases this with rfl | rfl | rfl
                    · rw [Nat.mul_zero] at ht; omega
                    · rw [Nat.mul_one] at ht; omega
                    · omega
                  · omega
                have hpa := phi_add_div_le hp.1 ⟨q, hq⟩
                have hq_eq : n / p = q := by rw [hq, Nat.mul_div_right q hp_pos]
                rw [hq_eq] at hpa
                have hm_le : m ≤ n - q + 1 := by omega
                by_cases ht_small : t ≤ 5
                · have ht_odd : t % 2 = 1 := by
                    have hmod : q % 2 = (p % 2) * (t % 2) % 2 := by rw [ht, Nat.mul_mod]
                    rw [hp_odd] at hmod
                    omega
                  have : t = 3 ∨ t = 5 := by omega
                  rcases this with rfl | rfl
                  · -- t = 3: n = 3 * p^2, phi(n) + 1 <= 2 * p^2 + 1 < k^2.
                    have hn_eq : n = 3 * (p * p) := by
                      calc n = p * (p * 3) := by rw [hq, ht]
                        _ = (p * p) * 3 := (Nat.mul_assoc p p 3).symm
                        _ = 3 * (p * p) := Nat.mul_comm (p * p) 3
                    have h3_dvd_n : 3 ∣ n := ⟨p * p, hn_eq⟩
                    have hpa3 := phi_add_div_le (by decide : 2 ≤ 3) h3_dvd_n
                    have hq3 : n / 3 = p * p := by
                      rw [hn_eq, Nat.mul_div_right (p * p) (by decide : 0 < 3)]
                    rw [hq3] at hpa3
                    have hm_le_2p2 : m ≤ 2 * (p * p) + 1 := by omega
                    by_cases hp_eq3 : p = 3
                    · subst hp_eq3
                      have hn27 : n = 27 := hn_eq
                      have hk5 : k = 5 := by
                        have h5 : 5 ≤ k := le_sqrt_of_sq_le (by omega)
                        have h6 : k ≤ 5 := by
                          apply Nat.le_of_not_gt; intro hg
                          have : 6 * 6 ≤ k * k := Nat.mul_le_mul (by omega) (by omega)
                          omega
                        omega
                      rw [hk5]; omega
                    · have hp_ge5 : 5 ≤ p := by omega
                      have hk_le : k ≤ 2 * p - 1 := by
                        apply Nat.le_of_not_gt
                        intro hgt
                        have hle : 2 * p ≤ k := by omega
                        have hsq_ge : (2 * p) * (2 * p) ≤ k * k := Nat.mul_le_mul hle hle
                        have h4p2 : (2 * p) * (2 * p) = 4 * (p * p) := by
                          calc (2 * p) * (2 * p)
                              = 2 * (p * (2 * p)) := Nat.mul_assoc 2 p (2 * p)
                            _ = 2 * ((2 * p) * p) := by rw [Nat.mul_comm p (2 * p)]
                            _ = 2 * (2 * (p * p)) := by rw [Nat.mul_assoc 2 p p]
                            _ = 4 * (p * p) := (Nat.mul_assoc 2 2 (p * p)).symm
                        have : 0 < p * p := Nat.mul_pos hp_pos hp_pos
                        omega
                      have hksq_eq : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
                        rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
                      have h5p : 5 * p ≤ p * p := Nat.mul_le_mul_right p hp_ge5
                      omega
                  · -- t = 5: n = 5 * p^2, phi(n) + 1 <= 4 * p^2 + 1 < k^2 (p=3 via 3 | 45).
                    have hn_eq : n = 5 * (p * p) := by
                      calc n = p * (p * 5) := by rw [hq, ht]
                        _ = (p * p) * 5 := (Nat.mul_assoc p p 5).symm
                        _ = 5 * (p * p) := Nat.mul_comm (p * p) 5
                    by_cases hp_eq3 : p = 3
                    · subst hp_eq3
                      have hn45 : n = 45 := hn_eq
                      have h3_dvd45 : 3 ∣ n := ⟨15, by omega⟩
                      have hpa3 := phi_add_div_le (by decide : 2 ≤ 3) h3_dvd45
                      have hk6 : k = 6 := by
                        have h6 : 6 ≤ k := le_sqrt_of_sq_le (by omega)
                        have h7 : k ≤ 6 := by
                          apply Nat.le_of_not_gt; intro hg
                          have : 7 * 7 ≤ k * k := Nat.mul_le_mul (by omega) (by omega)
                          omega
                        omega
                      rw [hk6]; omega
                    · have h5_dvd_n : 5 ∣ n := ⟨p * p, hn_eq⟩
                      have hpa5 := phi_add_div_le (by decide : 2 ≤ 5) h5_dvd_n
                      have hq5 : n / 5 = p * p := by
                        rw [hn_eq, Nat.mul_div_right (p * p) (by decide : 0 < 5)]
                      rw [hq5] at hpa5
                      have hm_le_4p2 : m ≤ 4 * (p * p) + 1 := by omega
                      have hp_ge5 : 5 ≤ p := by omega
                      have hk_le : k ≤ 3 * p - 1 := by
                        apply Nat.le_of_not_gt
                        intro hgt
                        have hle : 3 * p ≤ k := by omega
                        have hsq_ge : (3 * p) * (3 * p) ≤ k * k := Nat.mul_le_mul hle hle
                        have h9p2 : (3 * p) * (3 * p) = 9 * (p * p) := by
                          calc (3 * p) * (3 * p)
                              = 3 * (p * (3 * p)) := Nat.mul_assoc 3 p (3 * p)
                            _ = 3 * ((3 * p) * p) := by rw [Nat.mul_comm p (3 * p)]
                            _ = 3 * (3 * (p * p)) := by rw [Nat.mul_assoc 3 p p]
                            _ = 9 * (p * p) := (Nat.mul_assoc 3 3 (p * p)).symm
                        have : 0 < p * p := Nat.mul_pos hp_pos hp_pos
                        omega
                      have hksq_eq : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
                        rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
                      by_cases hp_eq5 : p = 5
                      · subst hp_eq5
                        have hn125 : n = 125 := hn_eq
                        have hk11 : k = 11 := by
                          have h11 : 11 ≤ k := le_sqrt_of_sq_le (by omega)
                          have h12 : k ≤ 11 := by
                            apply Nat.le_of_not_gt; intro hg
                            have : 12 * 12 ≤ k * k := Nat.mul_le_mul (by omega) (by omega)
                            omega
                          omega
                        rw [hk11]; omega
                      · have hp_ge7 : 7 ≤ p := by omega
                        have h7p : 7 * p ≤ p * p := Nat.mul_le_mul_right p hp_ge7
                        omega
                · -- t >= 6: (t - 1)^2 > 4 * t, so q - 1 = p * t - 1 > 2 * k >= n - k^2.
                  have ht6 : 6 ≤ t := by omega
                  have h4t : 4 * t < (t - 1) * (t - 1) := by
                    have hsq : (t - 1) * (t - 1) + 2 * (t - 1) + 1 = t * t := by
                      calc (t - 1) * (t - 1) + 2 * (t - 1) + 1
                          = (t - 1) * (t - 1) + (t - 1) + ((t - 1) + 1) := by omega
                        _ = ((t - 1) + 1) * ((t - 1) + 1) := by
                              rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
                        _ = t * t := by rw [show (t - 1) + 1 = t by omega]
                    have h6t : 6 * t ≤ t * t := Nat.mul_le_mul_right t ht6
                    omega
                  have h2k_lt_q : 2 * k + 1 < q := by
                    apply Nat.lt_of_not_ge
                    intro hge
                    have hsq_le : (q - 1) * (q - 1) ≤ (2 * k) * (2 * k) :=
                      Nat.mul_le_mul (by omega) (by omega)
                    have h2k_sq : (2 * k) * (2 * k) ≤ 4 * n := by
                      have h4k2 : (2 * k) * (2 * k) = 4 * (k * k) := by
                        calc (2 * k) * (2 * k)
                            = 2 * (k * (2 * k)) := Nat.mul_assoc 2 k (2 * k)
                          _ = 2 * ((2 * k) * k) := by rw [Nat.mul_comm k (2 * k)]
                          _ = 2 * (2 * (k * k)) := by rw [Nat.mul_assoc 2 k k]
                          _ = 4 * (k * k) := (Nat.mul_assoc 2 2 (k * k)).symm
                      rw [h4k2]
                      exact Nat.mul_le_mul_left 4 hk_sq
                    have h4n_lt : 4 * n < (q - 1) * (q - 1) := by
                      have hp2_pos : 0 < p * p := Nat.mul_pos hp_pos hp_pos
                      have h1 : 4 * (t * (p * p)) < ((t - 1) * (t - 1)) * (p * p) := by
                        rw [← Nat.mul_assoc 4 t (p * p)]
                        exact Nat.mul_lt_mul_of_pos_right h4t hp2_pos
                      have h4n_eq : 4 * n = 4 * (t * (p * p)) := by
                        rw [hq, ht]
                        calc 4 * (p * (p * t))
                            = 4 * ((p * p) * t) := by rw [← Nat.mul_assoc p p t]
                          _ = 4 * (t * (p * p)) := by rw [Nat.mul_comm (p * p) t]
                      have hptm1 : (p * (t - 1)) * (p * (t - 1)) =
                          ((t - 1) * (t - 1)) * (p * p) := by
                        calc (p * (t - 1)) * (p * (t - 1))
                            = p * ((t - 1) * (p * (t - 1))) := Nat.mul_assoc _ _ _
                          _ = p * (((t - 1) * p) * (t - 1)) := by rw [← Nat.mul_assoc (t - 1) p _]
                          _ = p * ((p * (t - 1)) * (t - 1)) := by rw [Nat.mul_comm (t - 1) p]
                          _ = p * (p * ((t - 1) * (t - 1))) := by rw [Nat.mul_assoc p (t - 1) _]
                          _ = (p * p) * ((t - 1) * (t - 1)) := by rw [← Nat.mul_assoc p p _]
                          _ = ((t - 1) * (t - 1)) * (p * p) := Nat.mul_comm _ _
                      have hptm1_le : p * (t - 1) ≤ q - 1 := by
                        rw [ht, Nat.mul_sub_left_distrib, Nat.mul_one]
                        have : p ≤ p * t := Nat.le_mul_of_pos_right p (by omega)
                        omega
                      have hsq_le2 : (p * (t - 1)) * (p * (t - 1)) ≤ (q - 1) * (q - 1) :=
                        Nat.mul_le_mul hptm1_le hptm1_le
                      calc 4 * n = 4 * (t * (p * p)) := h4n_eq
                        _ < ((t - 1) * (t - 1)) * (p * p) := h1
                        _ = (p * (t - 1)) * (p * (t - 1)) := hptm1.symm
                        _ ≤ (q - 1) * (q - 1) := hsq_le2
                    omega
                  have hksq_eq : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
                    rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
                  omega
            have hih := ih m hm_lt hm_ge1
            have hfm_le : stopTime m ≤ k - 1 := by
              apply Nat.le_of_not_gt
              intro hgt
              have hk_le : k ≤ stopTime m := by omega
              have : k * k ≤ stopTime m * stopTime m := Nat.mul_le_mul hk_le hk_le
              omega
            have hfn_le : stopTime n ≤ k := by
              have hk_pos : 1 ≤ k := le_sqrt_of_sq_le (by omega)
              rw [hstep']; omega
            exact Nat.le_trans (Nat.mul_le_mul hfn_le hfn_le) hk_sq

/-- Corollary: `stopTime n <= Nat.sqrt n` for all `n >= 1`. -/
theorem erdos409_le_nat_sqrt (n : Nat) (hn : 1 ≤ n) : stopTime n ≤ Nat.sqrt n :=
  le_sqrt_of_sq_le (erdos409_sqrt_tight n hn)

/-- Verified record values (0 axioms): `F(4) = 1`, `F(15) = 2`, `F(35) = 3`, `F(69) = 4`. -/
theorem erdos409_sample_records :
    stopTime 4 = 1 ∧ stopTime 15 = 2 ∧ stopTime 35 = 3 ∧ stopTime 69 = 4 := by
  decide

end Erdos409Sqrt
