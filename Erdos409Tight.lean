/-
Erdos #409 (n -> phi(n) + 1 stopping time F(n)):
Standalone Lean 4.37.1 formalization (zero Mathlib, zero Std import,
zero sorry, zero native_decide, zero warnings, std-3 axioms only,
compiled with -DautoImplicit=false).

Main Theorem (Erdos409Tight.erdos409_two_sqrt_bound):
  For ALL n >= 1:
    stopTime n * stopTime n <= 4 * n
  i.e., F(n) <= 2 * sqrt(n).

Strictly sharpens the 3 * sqrt(n) bound (9 * n) in Erdos409.lean by 1.5x
(2.25x in n).

Proof outline (pure elementary arithmetic, zero Mathlib):
  1. If n <= 1 or n is prime, F(n) = 0.
  2. If n >= 4 is even, m = phi(n) + 1 <= n / 2 + 1. For n >= 10,
     4 * (2n + 4) <= (2n - 5)^2 gives (F(m) + 1)^2 <= 4 * n; n in {4, 6, 8}
     are checked directly.
  3. If n >= 9 is odd composite with smallest prime factor p and q = n / p:
     - If p < q, then q >= p + 2 (both odd), so q^2 >= n + 2q.
       With m <= n - q + 1, 16m <= 16n - 16q + 16 < 16n - 8q + 25 <= (4q - 5)^2,
       giving 2 * F(m) + 1 <= 4q - 4 <= 4(n - m), hence (F(m) + 1)^2 <= 4n.
     - If p = q (so n = p^2, p >= 3 odd prime), then m = phi(p^2) + 1 = p^2 - p + 1.
       If m is prime, F(n) = 1. If m is composite with factor r <= s = m / r,
       then s >= p and p \nmid m forces s >= p + 1, so m' = phi(m) + 1 <= (p - 1)^2.
       By IH, F(m') <= 2p - 2, hence F(n) = F(m') + 2 <= 2p.
-/

namespace Erdos409Tight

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

/-- **Main Theorem (Erdos #409, sharp `2 * sqrt(n)` stopping-time bound):**
    For ALL `n >= 1`:
      `stopTime n * stopTime n <= 4 * n`. -/
theorem erdos409_two_sqrt_bound : ∀ n : Nat, 1 <= n -> stopTime n * stopTime n <= 4 * n := by
  intro n hn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hbase : n <= 1 ∨ isPrimeBool n = true
    · rcases hbase with hle1 | hpb
      · have : n = 1 := by omega
        subst this; decide
      · have : stopTime n = 0 := stopTime_zero_of_prime (isPrimeBool_sound hpb)
        rw [this]; simp
    · have hn2 : 2 <= n := by omega
      have hnp : ¬ IsPrime n := fun hp => hbase (Or.inr (isPrimeBool_complete hp))
      have hstep : stopTime n = 1 + stopTime (phi n + 1) := stopTime_step hn2 hnp
      let m := phi n + 1
      have hstep' : stopTime n = 1 + stopTime m := hstep
      -- Case 1: n is even.
      by_cases hev : n % 2 = 0
      · by_cases hsmall : n <= 10
        · have hn_ne2 : n ≠ 2 := by
            rintro rfl; exact hnp ⟨by decide, fun d hd => by
              have := Nat.le_of_dvd (by decide : 0 < 2) hd
              rcases hd with ⟨k, hk⟩
              have : d = 0 ∨ d = 1 ∨ d = 2 := by omega
              rcases this with rfl | rfl | rfl <;> omega⟩
          have : n = 4 ∨ n = 6 ∨ n = 8 ∨ n = 10 := by omega
          rcases this with rfl | rfl | rfl | rfl
          · exact (by decide : stopTime 4 * stopTime 4 <= 4 * 4)
          · exact (by decide : stopTime 6 * stopTime 6 <= 4 * 6)
          · exact (by decide : stopTime 8 * stopTime 8 <= 4 * 8)
          · exact (by decide : stopTime 10 * stopTime 10 <= 4 * 10)
        · have hn12 : 12 <= n := by omega
          have h2dvd : 2 ∣ n := ⟨n / 2, by omega⟩
          have hm_le : m <= n / 2 + 1 := by
            have := phi_add_div_le (by decide : 2 <= 2) h2dvd
            omega
          have hm_lt : m < n := by omega
          have hm_pos : 1 <= m := by omega
          have hih := ih m hm_lt hm_pos
          have hFm_sq : stopTime m * stopTime m <= 2 * n + 4 := by
            have := Nat.mul_le_mul_left 4 hm_le
            omega
          -- Since n >= 12, 4 * (2 * n + 4) <= (2 * n - 5)^2, so 2 * stopTime m <= 2 * n - 5.
          have h4Fm : 4 * (stopTime m * stopTime m) <= (2 * n - 5) * (2 * n - 5) := by
            have hpoly : 4 * (2 * n + 4) <= (2 * n - 5) * (2 * n - 5) := by
              have hsq : (2 * n - 5) * (2 * n - 5) = 4 * n * n - 20 * n + 25 := by
                have h1 : (2 * n - 5) * (2 * n - 5) + 20 * n = 4 * n * n + 25 := by
                  have hsub : 5 <= 2 * n := by omega
                  have hadd := Nat.sub_add_cancel hsub
                  calc (2 * n - 5) * (2 * n - 5) + 20 * n
                      = (2 * n - 5) * (2 * n - 5) + 10 * (2 * n - 5) + 50 := by omega
                    _ = ((2 * n - 5) + 5) * ((2 * n - 5) + 5) + 25 := by
                        simp [Nat.add_mul, Nat.mul_add]; omega
                    _ = (2 * n) * (2 * n) + 25 := by rw [hadd]
                    _ = 4 * n * n + 25 := by rw [show (4 : Nat) = 2 * 2 from rfl]; ac_rfl
                have : 20 * n <= 4 * n * n := by
                  have : 5 <= n := by omega
                  calc 20 * n = 4 * (5 * n) := by ac_rfl
                    _ <= 4 * (n * n) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right n this)
                    _ = 4 * n * n := (Nat.mul_assoc 4 n n).symm
                omega
              have hquad : 28 * n <= 4 * n * n := by
                have : 7 <= n := by omega
                calc 28 * n = 4 * (7 * n) := by ac_rfl
                  _ <= 4 * (n * n) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right n this)
                  _ = 4 * n * n := (Nat.mul_assoc 4 n n).symm
              omega
            omega
          have h2Fm_le : 2 * stopTime m <= 2 * n - 5 := by
            have : (2 * stopTime m) * (2 * stopTime m) <= (2 * n - 5) * (2 * n - 5) := by
              calc (2 * stopTime m) * (2 * stopTime m)
                  = 4 * (stopTime m * stopTime m) := by rw [show (4 : Nat) = 2 * 2 from rfl]; ac_rfl
                _ <= (2 * n - 5) * (2 * n - 5) := h4Fm
            apply Classical.byContradiction
            intro hgt
            have hlt' : 2 * n - 5 < 2 * stopTime m := by omega
            have := Nat.mul_lt_mul'' hlt' hlt'
            omega
          rw [hstep']
          have hexp : (1 + stopTime m) * (1 + stopTime m) =
              stopTime m * stopTime m + 2 * stopTime m + 1 := by
            simp [Nat.add_mul, Nat.mul_add]; omega
          omega
      · -- Case 2: n >= 9 is odd composite.
        rcases exists_small_prime_dvd hn2 hnp with ⟨p, hp, hpn, hp2⟩
        rcases hpn with ⟨q, hq⟩
        have hp_odd : p % 2 = 1 := by
          by_cases hpev : p % 2 = 0
          · rcases hp.2 2 ⟨p / 2, by omega⟩ with h | h
            · omega
            · have : n % 2 = 0 := by rw [hq, <- h, Nat.mul_mod]; simp
              omega
          · omega
        have hq_odd : q % 2 = 1 := by
          by_cases hqev : q % 2 = 0
          · have : n % 2 = 0 := by rw [hq, Nat.mul_mod, hqev]; simp
            omega
          · omega
        have hp3 : 3 <= p := by have := hp.1; omega
        have hp_le_q : p <= q := Nat.le_of_mul_le_mul_left (by rw [<- hq]; exact hp2) (by omega)
        have hq_eq : n / p = q := by rw [hq, Nat.mul_div_right q (by omega : 0 < p)]
        by_cases hp_lt_q : p < q
        · -- Subcase 2a: q >= p + 2 (both odd!), so q^2 >= n + 2q.
          have hq_ge : p + 2 <= q := by omega
          have hq5 : 5 <= q := by omega
          have hq_sq_ge : n + 2 * q <= q * q := by
            calc n + 2 * q = p * q + 2 * q := by rw [hq]
              _ = (p + 2) * q := by rw [Nat.add_mul]
              _ <= q * q := Nat.mul_le_mul_right q hq_ge
          have hm_le : m <= n - q + 1 := by
            have := phi_add_div_le hp.1 ⟨q, hq⟩
            rw [hq_eq] at this; omega
          have hm_lt : m < n := by omega
          have hih := ih m hm_lt (by omega)
          have h4Fm : (2 * stopTime m) * (2 * stopTime m) <= (4 * q - 5) * (4 * q - 5) := by
            have h16m : 16 * m <= 16 * n - 16 * q + 16 := by omega
            have hpoly : 16 * n - 8 * q + 25 <= (4 * q - 5) * (4 * q - 5) := by
              have hsub : 5 <= 4 * q := by omega
              have hadd := Nat.sub_add_cancel hsub
              have h1 : (4 * q - 5) * (4 * q - 5) + 40 * q = 16 * q * q + 25 := by
                calc (4 * q - 5) * (4 * q - 5) + 40 * q
                    = (4 * q - 5) * (4 * q - 5) + 10 * (4 * q - 5) + 50 := by omega
                  _ = ((4 * q - 5) + 5) * ((4 * q - 5) + 5) + 25 := by
                      simp [Nat.add_mul, Nat.mul_add]; omega
                  _ = (4 * q) * (4 * q) + 25 := by rw [hadd]
                  _ = 16 * q * q + 25 := by rw [show (16 : Nat) = 4 * 4 from rfl]; ac_rfl
              have h16q : 16 * n + 32 * q <= 16 * q * q := by
                calc 16 * n + 32 * q = 16 * (n + 2 * q) := by rw [Nat.mul_add]; ac_rfl
                  _ <= 16 * (q * q) := Nat.mul_le_mul_left 16 hq_sq_ge
                  _ = 16 * q * q := (Nat.mul_assoc 16 q q).symm
              have h16_ge : 8 * q <= 16 * n := by
                have hqn : q <= n := by rw [hq]; exact Nat.le_mul_of_pos_left q (by omega)
                omega
              omega
            calc (2 * stopTime m) * (2 * stopTime m)
                = 4 * (stopTime m * stopTime m) := by rw [show (4 : Nat) = 2 * 2 from rfl]; ac_rfl
              _ <= 4 * (4 * m) := Nat.mul_le_mul_left 4 hih
              _ = 16 * m := by omega
              _ <= 16 * n - 16 * q + 16 := h16m
              _ <= 16 * n - 8 * q + 25 := by omega
              _ <= (4 * q - 5) * (4 * q - 5) := hpoly
          have h2Fm_le : 2 * stopTime m <= 4 * q - 5 := by
            apply Classical.byContradiction
            intro hgt
            have hlt' : 4 * q - 5 < 2 * stopTime m := by omega
            have := Nat.mul_lt_mul'' hlt' hlt'
            omega
          rw [hstep']
          have hexp : (1 + stopTime m) * (1 + stopTime m) =
              stopTime m * stopTime m + 2 * stopTime m + 1 := by
            simp [Nat.add_mul, Nat.mul_add]; omega
          have hqn : q <= n := by rw [hq]; exact Nat.le_mul_of_pos_left q (by omega)
          omega
        · -- Subcase 2b: p = q, so n = p^2 (p >= 3 odd prime), m = p^2 - p + 1.
          have hpq : p = q := by omega
          subst hpq
          have hm_eq : m = p * p - p + 1 := by
            change phi n + 1 = p * p - p + 1
            rw [hq, phi_prime_sq hp]
          have hm_odd : m % 2 = 1 := by
            have hp2_ge : p <= p * p := Nat.le_mul_of_pos_right p (by omega)
            have : (p * p - p) % 2 = 0 := by
              have : (p * p) % 2 = 1 := by rw [Nat.mul_mod, hp_odd]
              omega
            omega
          by_cases hmp : IsPrime m
          · rw [hstep', stopTime_zero_of_prime hmp]
            have : 9 <= p * p := Nat.mul_le_mul hp3 hp3
            omega
          · have hm2 : 2 <= m := by
              have : p * p >= 3 * p := Nat.mul_le_mul_right p hp3
              omega
            have hstep2 : stopTime m = 1 + stopTime (phi m + 1) := stopTime_step hm2 hmp
            rcases exists_small_prime_dvd hm2 hmp with ⟨r, hr, hrm, hr2⟩
            rcases hrm with ⟨s, hs⟩
            have hr_le_s : r <= s := Nat.le_of_mul_le_mul_left (by rw [<- hs]; exact hr2) (by have := hr.1; omega)
            -- Show s >= p + 1 (since r * s = p^2 - p + 1 > (p - 1)^2 and p \nmid m).
            have hs_ge_p : p <= s := by
              by_cases hlt : s < p
              · have hle : s <= p - 1 := by omega
                have hrs : r * s <= (p - 1) * (p - 1) := Nat.mul_le_mul (by omega) hle
                have hsq1 : (p - 1) * (p - 1) + 2 * p = p * p + 1 := by
                  have hsub : 1 <= p := by omega
                  have hadd := Nat.sub_add_cancel hsub
                  calc (p - 1) * (p - 1) + 2 * p
                      = (p - 1) * (p - 1) + 2 * (p - 1) + 2 := by omega
                    _ = ((p - 1) + 1) * ((p - 1) + 1) + 1 := by
                        simp [Nat.add_mul, Nat.mul_add]; omega
                    _ = p * p + 1 := by rw [hadd]
                have hp2_ge : p <= p * p := Nat.le_mul_of_pos_right p (by omega)
                omega
              · omega
            have hs_ne_p : s ≠ p := by
              intro hsp
              have hpm : p ∣ m := ⟨r, by rw [hs, hsp, Nat.mul_comm]⟩
              have hp2_dvd : p ∣ p * p - p := ⟨p - 1, by
                have : p * (p - 1) = p * p - p := by rw [Nat.mul_sub_left_distrib, Nat.mul_one]
                exact this.symm⟩
              have h1_dvd : p ∣ 1 := by
                have : m = (p * p - p) + 1 := hm_eq
                rw [this] at hpm
                simpa [Nat.add_sub_cancel_left] using Nat.dvd_sub hpm hp2_dvd
              have := Nat.le_of_dvd (by decide : 0 < 1) h1_dvd; omega
            have hs_ge : p + 1 <= s := by omega
            let m' := phi m + 1
            have hm'_le : m' <= (p - 1) * (p - 1) := by
              have hpa := phi_add_div_le hr.1 ⟨s, hs⟩
              have hs_eq : m / r = s := by rw [hs, Nat.mul_div_right s (by have := hr.1; omega)]
              rw [hs_eq] at hpa
              have hsq1 : (p - 1) * (p - 1) + 2 * p = p * p + 1 := by
                have hsub : 1 <= p := by omega
                have hadd := Nat.sub_add_cancel hsub
                calc (p - 1) * (p - 1) + 2 * p
                    = (p - 1) * (p - 1) + 2 * (p - 1) + 2 := by omega
                  _ = ((p - 1) + 1) * ((p - 1) + 1) + 1 := by
                      simp [Nat.add_mul, Nat.mul_add]; omega
                  _ = p * p + 1 := by rw [hadd]
              have hp2_ge : p <= p * p := Nat.le_mul_of_pos_right p (by omega)
              omega
            have hm'_lt : m' < n := by
              have : (p - 1) * (p - 1) < p * p := Nat.mul_lt_mul'' (by omega) (by omega)
              omega
            have hih := ih m' hm'_lt (by omega)
            have hFm'_le : stopTime m' <= 2 * p - 2 := by
              have hsq : stopTime m' * stopTime m' <= (2 * p - 2) * (2 * p - 2) := by
                have : (2 * p - 2) * (2 * p - 2) = 4 * ((p - 1) * (p - 1)) := by
                  have : 2 * p - 2 = 2 * (p - 1) := by omega
                  rw [this, show (4 : Nat) = 2 * 2 from rfl]; ac_rfl
                omega
              apply Classical.byContradiction
              intro hgt
              have hlt' : 2 * p - 2 < stopTime m' := by omega
              have := Nat.mul_lt_mul'' hlt' hlt'
              omega
            have hFn_le : stopTime n <= 2 * p := by
              rw [hstep', hstep2]
              change 1 + (1 + stopTime m') <= 2 * p
              omega
            calc stopTime n * stopTime n
                <= (2 * p) * (2 * p) := Nat.mul_le_mul hFn_le hFn_le
              _ = 4 * (p * p) := by rw [show (4 : Nat) = 2 * 2 from rfl]; ac_rfl
              _ = 4 * n := by rw [hq]

/-- Sanity checks on sample values: `F(4)=1, F(15)=2, F(35)=3, F(69)=4`. -/
theorem erdos409_sample_records :
    stopTime 4 = 1 ∧ stopTime 15 = 2 ∧ stopTime 35 = 3 ∧ stopTime 69 = 4 := by
  decide

end Erdos409Tight

/-! ### Axiom audit -/

#print axioms Erdos409Tight.phi_add_div_le
#print axioms Erdos409Tight.phi_prime_sq
#print axioms Erdos409Tight.erdos409_two_sqrt_bound
#print axioms Erdos409Tight.erdos409_sample_records
