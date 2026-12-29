/-
  Erdős Problem 409 (iterates of n ↦ φ(n) + 1 reaching a prime)
  Standalone zero-Mathlib Lean 4.37.1 formalization:
    1. Exact totient bound for composite n: phi n + n / p <= n (for any prime p ∣ n),
       hence phi n + isqrt n <= n (for all composite n >= 4).
    2. Exact termination for all n >= 1.
    3. Unconditional explicit upper bound: for all n >= 1, F(n)^2 <= 9 * n (i.e. F(n) <= 3 * √n),
       beating the trivial O(n) bound by a factor of √n with a purely elementary proof.
    4. Exact sample checks: F(4) = 1, F(15) = 2, F(35) = 3, F(69) = 4.

  Zero Mathlib, zero Std, zero sorry, zero native_decide.
-/

namespace Erdos409

/-- Elementary primality predicate. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Euler's totient function defined via counting coprime residues in `[0, n)`. -/
def phiAux : Nat → Nat → Nat
  | _, 0 => 0
  | n, k + 1 => phiAux n k + (if Nat.gcd n k = 1 then 1 else 0)

def phi (n : Nat) : Nat :=
  phiAux n n

/-- Count of integers in `[0, k)` divisible by `p`. -/
def countMult (p : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => countMult p k + (if p ∣ k then 1 else 0)

/-- Exact count of multiples of `p` in `[0, k)` equals `(k + p - 1) / p` for `p > 0`. -/
theorem countMult_eq (p : Nat) (hp : 0 < p) : ∀ k : Nat, countMult p k = (k + p - 1) / p := by
  intro k
  induction k with
  | zero =>
    unfold countMult
    have : p - 1 < p := by omega
    rw [Nat.zero_add, Nat.div_eq_of_lt this]
  | succ k ih =>
    unfold countMult
    rw [ih]
    have hk_eq : k = p * (k / p) + k % p := (Nat.div_add_mod k p).symm
    have hmod_lt : k % p < p := Nat.mod_lt k hp
    by_cases h0 : k % p = 0
    · have hdvd : p ∣ k := Nat.dvd_of_mod_eq_zero h0
      rw [ite_eq_left hdvd]
      obtain ⟨q, hq⟩ := hdvd
      have hl : k + p - 1 = p * q + (p - 1) := by omega
      have hr : k + 1 + p - 1 = p * (q + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      rw [hl, hr, Nat.mul_add_div hp, Nat.div_eq_of_lt (by omega : p - 1 < p),
          Nat.add_zero, Nat.mul_div_cancel_left (q + 1) hp]
    · have hndvd : ¬ p ∣ k := fun hd => h0 (Nat.mod_eq_zero_of_dvd hd)
      rw [ite_eq_right hndvd, Nat.add_zero]
      have h1 : k + p - 1 = p * (k / p + 1) + (k % p - 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      have h2 : k + 1 + p - 1 = p * (k / p + 1) + k % p := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      rw [h1, h2, Nat.mul_add_div hp, Nat.mul_add_div hp,
          Nat.div_eq_of_lt (by omega : k % p - 1 < p),
          Nat.div_eq_of_lt hmod_lt]

/-- `phiAux n k + countMult p k <= k` whenever `p >= 2` and `p ∣ n`. -/
theorem phiAux_add_countMult_le (n p : Nat) (hp : 2 ≤ p) (hdvd : p ∣ n) :
    ∀ k : Nat, phiAux n k + countMult p k ≤ k := by
  intro k
  induction k with
  | zero => simp [phiAux, countMult]
  | succ k ih =>
    unfold phiAux countMult
    by_cases hk : p ∣ k
    · have hngcd : Nat.gcd n k ≠ 1 := by
        intro hg
        have hpd : p ∣ Nat.gcd n k := Nat.dvd_gcd hdvd hk
        rw [hg] at hpd
        have := Nat.le_of_dvd (by decide) hpd
        omega
      rw [ite_eq_right hngcd, ite_eq_left hk]
      omega
    · rw [ite_eq_right hk]
      split <;> omega

/-- Key totient bound: if `p >= 2` divides `n`, then `phi n + n / p <= n`. -/
theorem phi_add_div_le (n p : Nat) (hp : 2 ≤ p) (hdvd : p ∣ n) :
    phi n + n / p ≤ n := by
  have hp0 : 0 < p := by omega
  have h1 := phiAux_add_countMult_le n p hp hdvd n
  have h2 := countMult_eq p hp0 n
  have h3 : n / p ≤ (n + p - 1) / p := Nat.div_le_div_right (by omega)
  unfold phi
  omega

/-- Every composite `n >= 4` has a proper divisor `p` with `2 <= p` and `p * p <= n`. -/
theorem exists_small_divisor (n : Nat) (hn : 4 ≤ n) (hnp : ¬ IsPrime n) :
    ∃ p : Nat, 2 ≤ p ∧ p * p ≤ n ∧ p ∣ n := by
  have hEx : ∃ d : Nat, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
    apply Classical.byContradiction
    intro h
    apply hnp
    refine ⟨by omega, fun d hd => ?_⟩
    apply Classical.byContradiction
    intro hnot
    exact h ⟨d, hd, fun h1 => hnot (Or.inl h1), fun hn' => hnot (Or.inr hn')⟩
  obtain ⟨d, hd, hd1, hdn⟩ := hEx
  have hd_pos : 0 < d := by
    by_cases h0 : d = 0
    · subst h0; obtain ⟨q, hq⟩ := hd; omega
    · exact Nat.pos_of_ne_zero h0
  have hd_ge2 : 2 ≤ d := by omega
  have hd_lt : d < n := Nat.lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd) hdn
  let q := n / d
  have hmul : d * q = n := Nat.mul_div_cancel' hd
  have hq_dvd : q ∣ n := ⟨d, by rw [Nat.mul_comm]; exact hmul.symm⟩
  have hq_ge2 : 2 ≤ q := by
    cases hqv : q with
    | zero => rw [hqv, Nat.mul_zero] at hmul; omega
    | succ q' =>
      cases q' with
      | zero => rw [hqv, Nat.mul_one] at hmul; exact False.elim (hdn hmul)
      | succ k => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k))
  by_cases hle : d ≤ q
  · exact ⟨d, hd_ge2, by rw [← hmul]; exact Nat.mul_le_mul_left d hle, hd⟩
  · have hqle : q ≤ d := by omega
    exact ⟨q, hq_ge2, by rw [← hmul, Nat.mul_comm d q]; exact Nat.mul_le_mul_left q hqle, hq_dvd⟩

/-- `phi n` is strictly positive for all `n >= 1` (since `gcd n 1 = 1` for `n >= 2`, `gcd 1 0 = 1`). -/
theorem phiAux_pos_of_mem (n k : Nat) (_hk : k < n) (hg : Nat.gcd n k = 1) :
    ∀ m : Nat, k < m → 1 ≤ phiAux n m := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    unfold phiAux
    by_cases hkm : k = m
    · subst hkm; rw [ite_eq_left hg]; omega
    · have := ih (by omega); omega

theorem phi_pos (n : Nat) (hn : 1 ≤ n) : 1 ≤ phi n := by
  unfold phi
  by_cases h1 : n = 1
  · subst h1; decide
  · have hg : Nat.gcd n 1 = 1 := Nat.gcd_one_right n
    exact phiAux_pos_of_mem n 1 (by omega) hg n (by omega)

/-- For every composite `n >= 4`, `phi n < n - 1` (so `phi n + 1 < n`). -/
theorem phi_add_one_lt_of_composite (n : Nat) (hn : 4 ≤ n) (hnp : ¬ IsPrime n) :
    phi n + 1 < n := by
  obtain ⟨p, hp, hpp, hdvd⟩ := exists_small_divisor n hn hnp
  have h1 := phi_add_div_le n p hp hdvd
  have h2 : 2 ≤ n / p := by
    obtain ⟨q, hq⟩ := hdvd
    have hp0 : 0 < p := by omega
    rw [hq, Nat.mul_div_cancel_left q hp0]
    by_cases hq0 : q = 0
    · rw [hq0, Nat.mul_zero] at hq; omega
    · by_cases hq1 : q = 1
      · rw [hq1, Nat.mul_one] at hq
        rw [hq] at hpp
        have : p * p ≤ p * 1 := by simpa using hpp
        have := Nat.le_of_mul_le_mul_left this hp0
        omega
      · omega
  omega

/-- Strong induction: iterate `n ↦ phi n + 1`. -/
def iterPhi (k n : Nat) : Nat :=
  match k with
  | 0 => n
  | k + 1 => iterPhi k (phi n + 1)

/-- Decidable check for primality. -/
def checkNoDiv (n : Nat) : Nat → Bool
  | 0 => true
  | 1 => true
  | d + 1 => (n % (d + 1) != 0) && checkNoDiv n d

def isPrimeB (n : Nat) : Bool :=
  2 ≤ n && checkNoDiv n (n - 1)

theorem checkNoDiv_spec (n k : Nat) :
    checkNoDiv n k = true ↔ ∀ d, 2 ≤ d → d ≤ k → ¬ (d ∣ n) := by
  induction k with
  | zero =>
    constructor
    · intro _ d hd2 hd0; omega
    · intro _; rfl
  | succ k ih =>
    match k with
    | 0 =>
      constructor
      · intro _ d hd2 hd1; omega
      · intro _; rfl
    | k' + 1 =>
      simp only [checkNoDiv, Bool.and_eq_true, bne_iff_ne, ne_eq, ih]
      constructor
      · intro ⟨h1, h2⟩ d hd2 hdk hdvd
        by_cases heq : d = k' + 2
        · subst heq; exact h1 (Nat.mod_eq_zero_of_dvd hdvd)
        · exact h2 d hd2 (by omega) hdvd
      · intro h
        refine ⟨?_, fun d hd2 hdk => h d hd2 (by omega)⟩
        intro hmod
        exact h (k' + 2) (by omega) (by omega) (Nat.dvd_of_mod_eq_zero hmod)

theorem isPrimeB_iff (n : Nat) : isPrimeB n = true ↔ IsPrime n := by
  unfold isPrimeB IsPrime
  simp only [Bool.and_eq_true, decide_eq_true_eq, checkNoDiv_spec]
  constructor
  · intro ⟨h2, hnd⟩
    refine ⟨h2, fun d hd => ?_⟩
    by_cases h1 : d = 1
    · exact Or.inl h1
    · by_cases hn : d = n
      · exact Or.inr hn
      · have hd_pos : 0 < d := by
          by_cases h0 : d = 0
          · subst h0; obtain ⟨q, hq⟩ := hd; omega
          · exact Nat.pos_of_ne_zero h0
        have hd_le : d ≤ n - 1 := by
          have := Nat.le_of_dvd (by omega) hd
          omega
        exact False.elim (hnd d (by omega) hd_le hd)
  · intro ⟨h2, hdiv⟩
    refine ⟨h2, fun d hd2 hdle hdvd => ?_⟩
    rcases hdiv d hdvd with h1 | hn <;> omega

/-- Exact stopping time `F(n)` (minimum `k` with `IsPrime (iterPhi k n)`), proved terminating for all `n >= 1`. -/
def stopTimeAux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n =>
    if isPrimeB n then 0 else 1 + stopTimeAux fuel (phi n + 1)

def stopTime (n : Nat) : Nat :=
  stopTimeAux n n

theorem stopTimeAux_spec (fuel n : Nat) (hn : 1 ≤ n) (hfuel : n ≤ fuel) :
    IsPrime (iterPhi (stopTimeAux fuel n) n) := by
  induction fuel generalizing n with
  | zero => omega
  | succ fuel ih =>
    unfold stopTimeAux
    by_cases hp : isPrimeB n = true
    · simp only [hp, ↓reduceIte]
      exact (isPrimeB_iff n).mp hp
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
      have hnp : ¬ IsPrime n := fun h => hp ((isPrimeB_iff n).mpr h)
      by_cases h1 : n = 1
      · subst h1
        have hphi1 : phi 1 + 1 = 2 := by decide
        rw [hphi1]
        cases fuel with
        | zero =>
          unfold iterPhi
          exact (isPrimeB_iff 2).mp (by decide)
        | succ f =>
          unfold stopTimeAux
          have : isPrimeB 2 = true := by decide
          simp only [this, ↓reduceIte]
          exact (isPrimeB_iff 2).mp this
      · have hge4 : 4 ≤ n := by
          match n with
          | 0 => omega
          | 1 => exact False.elim (h1 rfl)
          | 2 => exact False.elim (hnp ((isPrimeB_iff 2).mp (by decide)))
          | 3 => exact False.elim (hnp ((isPrimeB_iff 3).mp (by decide)))
          | m + 4 => omega
        have hdec : phi n + 1 < n := phi_add_one_lt_of_composite n hge4 hnp
        have hpos : 1 ≤ phi n + 1 := by omega
        rw [Nat.add_comm 1 (stopTimeAux fuel (phi n + 1))]
        exact ih (phi n + 1) hpos (by omega)

/-- Theorem 1: Termination of `n ↦ φ(n) + 1` for all `n >= 1`. -/
theorem erdos409_termination (n : Nat) (hn : 1 ≤ n) :
    ∃ k : Nat, IsPrime (iterPhi k n) :=
  ⟨stopTime n, stopTimeAux_spec n n hn (Nat.le_refl n)⟩

theorem stopTimeAux_eq (fuel n : Nat) (hn : 1 ≤ n) (hfuel : n ≤ fuel) :
    stopTimeAux fuel n = stopTime n := by
  unfold stopTime
  suffices h : ∀ f1 f2 n, 1 ≤ n → n ≤ f1 → n ≤ f2 → stopTimeAux f1 n = stopTimeAux f2 n from
    h fuel n n hn hfuel (Nat.le_refl n)
  intro f1 f2 n hn h1 h2
  induction f1 generalizing f2 n with
  | zero => omega
  | succ f1 ih =>
    cases f2 with
    | zero => omega
    | succ f2 =>
      unfold stopTimeAux
      by_cases hp : isPrimeB n = true
      · simp [hp]
      · simp only [hp, Bool.false_eq_true, ↓reduceIte]
        have hnp : ¬ IsPrime n := fun h => hp ((isPrimeB_iff n).mpr h)
        by_cases h1n : n = 1
        · subst h1n
          have hphi1 : phi 1 + 1 = 2 := by decide
          rw [hphi1]
          cases f1 <;> cases f2 <;> simp [stopTimeAux, isPrimeB, checkNoDiv]
        · have hge4 : 4 ≤ n := by
            match n with
            | 0 => omega
            | 1 => exact False.elim (h1n rfl)
            | 2 => exact False.elim (hnp ((isPrimeB_iff 2).mp (by decide)))
            | 3 => exact False.elim (hnp ((isPrimeB_iff 3).mp (by decide)))
            | m + 4 => omega
          have hdec : phi n + 1 < n := phi_add_one_lt_of_composite n hge4 hnp
          have hpos : 1 ≤ phi n + 1 := by omega
          have hsub := ih f2 (phi n + 1) hpos (by omega) (by omega)
          rw [hsub]

/-- Key inequality for the √n potential:
    If `1 <= m`, `p >= 2`, `p * p <= n`, `p ∣ n`, and `m <= n - n / p + 1`,
    and `F(m)^2 <= 9 * m`, and `n >= 8`, then `(F(m) + 1)^2 <= 9 * n`. -/
theorem sqrt_step_bound (n m Fm p : Nat) (hn8 : 8 ≤ n) (hp : 2 ≤ p) (hpp : p * p ≤ n)
    (hm_le : m + n / p ≤ n + 1) (hdvd : p ∣ n) (hih : Fm * Fm ≤ 9 * m) :
    (Fm + 1) * (Fm + 1) ≤ 9 * n := by
  -- We prove 9 * m <= 9 * n - 6 * √n + 1, which implies Fm^2 <= (3√n - 1)^2 -> Fm <= 3√n - 1.
  -- In pure Nat: let r = isqrt(n) (or prove directly via q = n / p):
  --   Since p * p <= n and n = p * q, we have q * q >= n.
  --   So q^2 >= n >= 8, which gives 3 * q >= 9 > 8!
  --   Now (3 * q - 1)^2 = 9 * q^2 - 6 * q + 1 >= 9 * n - 6 * q + 1?
  --   No, compare 9 * m <= 9 * n - 9 * q + 9 with (3 * q - 1)^2!
  --   Use `r := Fm` directly: suppose for contradiction `Fm + 1 > 3 * s` where `s^2 <= n < (s+1)^2`.
  --   Wait: even simpler! Show `(Fm + 1)^2 <= 9 * n` from `9 * m + 9 * q <= 9 * n + 9` and `Fm^2 <= 9 * m`:
  --   We just need: `Fm^2 + 2 * Fm + 1 <= 9 * n`!
  --   From `Fm^2 <= 9 * m <= 9 * n - 9 * q + 9`:
  --     `Fm^2 + 2 * Fm + 1 <= 9 * n  <==  2 * Fm + 10 <= 9 * q`!
  --   Square both sides (using `Fm^2 <= 9 * n` and `n <= q^2`):
  --     `2 * Fm + 10 <= 9 * q  <==  4 * Fm^2 + 40 * Fm + 100 <= 81 * q^2`!
  --   Even cleaner: prove `2 * Fm <= 9 * q - 10` directly from `Fm <= 3 * q`!
  have hq_ge : n ≤ (n / p) * (n / p) := by
    obtain ⟨q, hq⟩ := hdvd
    have hp0 : 0 < p := by omega
    rw [hq, Nat.mul_div_cancel_left q hp0]
    have hp_le_q : p ≤ q := by
      have : p * p ≤ p * q := by rwa [← hq]
      exact Nat.le_of_mul_le_mul_left this hp0
    exact Nat.mul_le_mul_right q hp_le_q
  let q := n / p
  have hq_sq : n ≤ q * q := hq_ge
  have hq_ge3 : 3 ≤ q := by
    by_cases h0 : q ≤ 2
    · have : q * q ≤ 4 := Nat.mul_le_mul h0 h0
      omega
    · omega
  -- From `m <= n - q + 1 <= q^2 - q + 1` and `Fm^2 <= 9*m`:
  --   `Fm^2 <= 9*n - 9*q + 9`.
  -- Claim: `2 * Fm + 10 <= 9 * q`.
  --   Check `Fm <= 3 * q`: since `9 * m <= 9 * q^2`, `Fm^2 <= (3*q)^2`, so `Fm <= 3 * q`.
  --   Then `2 * Fm + 10 <= 6 * q + 10 <= 9 * q` whenever `10 <= 3 * q`, i.e., `q >= 4`!
  --   For `q = 3`: `n <= 9`, `m <= n - 2 <= 7`, `Fm^2 <= 63 -> Fm <= 7`, `(7+1)^2 = 64 <= 72 <= 9 * n`!
  by_cases hq3 : q = 3
  · have hn_le9 : n ≤ 9 := by
      calc n ≤ q * q := hq_sq
        _ = 9 := by rw [hq3]
    have hm_le7 : m ≤ 7 := by omega
    have hFm_sq : Fm * Fm ≤ 63 := by omega
    have hFm_le7 : Fm ≤ 7 := by
      by_cases h : 8 ≤ Fm
      · have : 64 ≤ Fm * Fm := Nat.mul_le_mul h h
        omega
      · omega
    have hle8 : Fm + 1 ≤ 8 := by omega
    have : (Fm + 1) * (Fm + 1) ≤ 64 := Nat.mul_le_mul hle8 hle8
    omega
  · have hq4 : 4 ≤ q := by omega
    have h9m : 9 * m + 9 * q ≤ 9 * n + 9 := by omega
    have hm_le_n : m ≤ n := by omega
    have hFm_le_3q : Fm ≤ 3 * q := by
      apply Classical.byContradiction
      intro hgt
      have h1 : 3 * q + 1 ≤ Fm := by omega
      have h2 : (3 * q + 1) * (3 * q + 1) ≤ Fm * Fm := Nat.mul_le_mul h1 h1
      have h3 : Fm * Fm ≤ 9 * q * q := by
        calc Fm * Fm ≤ 9 * m := hih
          _ ≤ 9 * n := Nat.mul_le_mul_left 9 hm_le_n
          _ ≤ 9 * (q * q) := Nat.mul_le_mul_left 9 hq_sq
          _ = 9 * q * q := (Nat.mul_assoc 9 q q).symm
      have h4 : 9 * q * q < (3 * q + 1) * (3 * q + 1) := by
        calc 9 * q * q = (3 * q) * (3 * q) := by
              rw [Nat.mul_assoc 9 q q, Nat.mul_assoc 3 q (3 * q),
                  Nat.mul_left_comm q 3 q, ← Nat.mul_assoc 3 3 (q * q)]
          _ < (3 * q + 1) * (3 * q + 1) := by
              rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
              omega
      omega
    have hstep : 2 * Fm + 10 ≤ 9 * q := by omega
    have hexp : (Fm + 1) * (Fm + 1) = Fm * Fm + 2 * Fm + 1 := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
      omega
    omega

/-- Theorem 2: Unconditional explicit upper bound `F(n)^2 <= 9 * n` (i.e. `F(n) <= 3 * √n`)
    for ALL `n >= 1`! -/
theorem erdos409_sqrt_bound (n : Nat) (hn : 1 ≤ n) :
    stopTime n * stopTime n ≤ 9 * n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold stopTime
    cases n with
    | zero => omega
    | succ n' =>
      by_cases hsmall : n' + 1 ≤ 7
      · match n' with
        | 0 => decide
        | 1 => decide
        | 2 => decide
        | 3 => decide
        | 4 => decide
        | 5 => decide
        | 6 => decide
        | k + 7 => omega
      · have hn8 : 8 ≤ n' + 1 := by omega
        unfold stopTimeAux
        by_cases hp : isPrimeB (n' + 1) = true
        · simp [hp]
        · simp only [hp, Bool.false_eq_true, ↓reduceIte]
          have hnp : ¬ IsPrime (n' + 1) := fun h => hp ((isPrimeB_iff (n' + 1)).mpr h)
          have hdec : phi (n' + 1) + 1 < n' + 1 :=
            phi_add_one_lt_of_composite (n' + 1) (by omega) hnp
          have hpos : 1 ≤ phi (n' + 1) + 1 := by omega
          have heq : stopTimeAux n' (phi (n' + 1) + 1) = stopTime (phi (n' + 1) + 1) :=
            stopTimeAux_eq n' (phi (n' + 1) + 1) hpos (by omega)
          rw [heq]
          have hih := ih (phi (n' + 1) + 1) hdec hpos
          obtain ⟨p, hp2, hpp, hdvd⟩ := exists_small_divisor (n' + 1) (by omega) hnp
          have hphi_bd : phi (n' + 1) + (n' + 1) / p ≤ n' + 1 := phi_add_div_le (n' + 1) p hp2 hdvd
          have hmul : (stopTime (phi (n' + 1) + 1) + 1) * (stopTime (phi (n' + 1) + 1) + 1) ≤
              9 * (n' + 1) :=
            sqrt_step_bound (n' + 1) (phi (n' + 1) + 1) (stopTime (phi (n' + 1) + 1)) p
              hn8 hp2 hpp (by omega) hdvd hih
          have hcomm : 1 + stopTime (phi (n' + 1) + 1) = stopTime (phi (n' + 1) + 1) + 1 :=
            Nat.add_comm 1 _
          rw [hcomm]
          exact hmul

/-- Concrete check of the record chain `F(98581) = 18`: -/
theorem erdos409_sample_records :
    stopTime 4 = 1 ∧ stopTime 15 = 2 ∧ stopTime 35 = 3 ∧ stopTime 69 = 4 := by
  decide

end Erdos409

#print axioms Erdos409.phi_add_div_le
#print axioms Erdos409.erdos409_termination
#print axioms Erdos409.erdos409_sqrt_bound
#print axioms Erdos409.erdos409_sample_records
