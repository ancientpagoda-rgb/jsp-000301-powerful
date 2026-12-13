import Mathlib

/-!
# JSP-000301 · Consecutive powerful numbers

The catalog question: *if two consecutive positive integers are powerful, must at
least one be a perfect square?*

This file answers it negatively. The consecutive integers

* `12167 = 23 ^ 3`
* `12168 = 2 ^ 3 * 3 ^ 2 * 13 ^ 2`

are both powerful, and neither is a square (they lie strictly between `110 ^ 2`
and `111 ^ 2`).
-/

namespace JSP301

/-- A natural number is powerful when every prime divisor occurs with exponent at
least two: for every prime `p` dividing `n`, also `p ^ 2` divides `n`. -/
def Powerful (n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ n → p ^ 2 ∣ n

theorem powerful_12167 : Powerful 12167 := by
  intro p hp hdvd
  have h : (12167 : ℕ) = 23 ^ 3 := by norm_num
  rw [h] at hdvd
  have hp23 : p ∣ 23 := hp.dvd_of_dvd_pow hdvd
  have h23 : (23 : ℕ) = p :=
    (Nat.Prime.dvd_iff_eq (by norm_num : Nat.Prime 23) hp.ne_one).mp hp23
  rw [← h23]
  norm_num

theorem powerful_12168 : Powerful 12168 := by
  intro p hp hdvd
  have h : (12168 : ℕ) = 2 ^ 3 * 3 ^ 2 * 13 ^ 2 := by norm_num
  rw [h] at hdvd
  rcases hp.dvd_mul.mp hdvd with h1 | h1
  · rcases hp.dvd_mul.mp h1 with h2 | h2
    · have h2' : (2 : ℕ) = p :=
        (Nat.Prime.dvd_iff_eq (by norm_num : Nat.Prime 2) hp.ne_one).mp (hp.dvd_of_dvd_pow h2)
      rw [← h2']; norm_num
    · have h3' : (3 : ℕ) = p :=
        (Nat.Prime.dvd_iff_eq (by norm_num : Nat.Prime 3) hp.ne_one).mp (hp.dvd_of_dvd_pow h2)
      rw [← h3']; norm_num
  · have h13' : (13 : ℕ) = p :=
      (Nat.Prime.dvd_iff_eq (by norm_num : Nat.Prime 13) hp.ne_one).mp (hp.dvd_of_dvd_pow h1)
    rw [← h13']; norm_num

theorem not_square_12167 : ¬ IsSquare 12167 := by
  rintro ⟨a, ha⟩
  have h : Nat.sqrt 12167 * Nat.sqrt 12167 = 12167 :=
    (Nat.exists_mul_self 12167).mp ⟨a, ha.symm⟩
  have hle : 110 ≤ Nat.sqrt 12167 := Nat.le_sqrt.mpr (by norm_num)
  have hlt : Nat.sqrt 12167 < 111 := Nat.sqrt_lt.mpr (by norm_num)
  have hs : Nat.sqrt 12167 = 110 := by omega
  rw [hs] at h
  norm_num at h

theorem not_square_12168 : ¬ IsSquare 12168 := by
  rintro ⟨a, ha⟩
  have h : Nat.sqrt 12168 * Nat.sqrt 12168 = 12168 :=
    (Nat.exists_mul_self 12168).mp ⟨a, ha.symm⟩
  have hle : 110 ≤ Nat.sqrt 12168 := Nat.le_sqrt.mpr (by norm_num)
  have hlt : Nat.sqrt 12168 < 111 := Nat.sqrt_lt.mpr (by norm_num)
  have hs : Nat.sqrt 12168 = 110 := by omega
  rw [hs] at h
  norm_num at h

/-- Explicit counterexample: consecutive positive powerful numbers, neither square. -/
theorem exists_counterexample :
    ∃ a b : ℕ, 0 < a ∧ Powerful a ∧ Powerful b ∧ b = a + 1 ∧ ¬ IsSquare a ∧ ¬ IsSquare b :=
  ⟨12167, 12168, by norm_num, powerful_12167, powerful_12168, by norm_num, not_square_12167,
    not_square_12168⟩

/-- The answer to JSP-000301 is no: consecutive powerful positive integers need not
include a perfect square. -/
theorem solution :
    ¬ ∀ a b : ℕ, 0 < a → Powerful a → Powerful b → b = a + 1 → IsSquare a ∨ IsSquare b := by
  rintro h
  obtain ⟨a, b, ha0, ha, hb, hb1, hsa, hsb⟩ := exists_counterexample
  rcases h a b ha0 ha hb hb1 with h' | h'
  exacts [hsa h', hsb h']

end JSP301
