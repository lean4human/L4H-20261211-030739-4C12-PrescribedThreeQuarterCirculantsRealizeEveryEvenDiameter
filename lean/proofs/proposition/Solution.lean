import Target

private lemma int_dvd_of_zmod_eq {N : ℕ} {a b : ℤ} (h : (a : ZMod N) = (b : ZMod N)) :
    (N : ℤ) ∣ (a - b) := by
  have h0 : ((a - b : ℤ) : ZMod N) = 0 := by
    push_cast
    exact sub_eq_zero.mpr h
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (a - b) N).mp h0

private lemma cover_general {N b d k Q R : ℕ}
    (hd : b + d = N) (hdpos : 0 < d) (hNpos : 0 < N)
    (hN : N = Q * d + R) (hRlt : R < d)
    (hcaseA : Q + R ≤ 2 * k + 1)
    (hcaseB : Q + d ≤ k + R + 1)
    (z : ZMod N) :
    ∃ m n : ℕ, m + n ≤ k ∧
      (z = (m : ZMod N) + (n : ZMod N) * (b : ZMod N) ∨
       z = -(m : ZMod N) + (n : ZMod N) * (b : ZMod N) ∨
       z = (m : ZMod N) - (n : ZMod N) * (b : ZMod N)) := by
  have : NeZero N := ⟨Nat.ne_of_gt hNpos⟩
  have hb : (b : ZMod N) = -(d : ZMod N) := by
    have hbd : (b : ZMod N) + (d : ZMod N) = 0 := by
      rw [← Nat.cast_add, hd, ZMod.natCast_self]
    exact eq_neg_of_add_eq_zero_left hbd
  let x : ℕ := z.val
  have hxlt : x < N := z.val_lt
  have hxz : (x : ZMod N) = z := ZMod.natCast_zmod_val z
  let q := x / d
  let r := x % d
  have hqr : q * d + r = x := by
    change (x / d) * d + x % d = x
    rw [Nat.mul_comm]
    exact Nat.div_add_mod x d
  have hrlt : r < d := Nat.mod_lt x hdpos
  if h1 : q + r ≤ k then
    refine ⟨r, q, by omega, Or.inr (Or.inr ?_)⟩
    rw [← hxz, hb]
    have hcast : (x : ZMod N) = (r : ZMod N) + (q : ZMod N) * (d : ZMod N) := by
      rw [← hqr]
      push_cast
      ring
    rw [hcast]
    ring
  else
    let y := N - x
    let q1 := y / d
    let r1 := y % d
    have hqr1 : q1 * d + r1 = y := by
      change (y / d) * d + y % d = y
      rw [Nat.mul_comm]
      exact Nat.div_add_mod y d
    have hr1lt : r1 < d := Nat.mod_lt y hdpos
    if h2 : q1 + r1 ≤ k then
      refine ⟨r1, q1, by omega, Or.inr (Or.inl ?_)⟩
      rw [← hxz, hb]
      have hxy : x + y = N := by omega
      have hcast : (x : ZMod N) + ((r1 : ZMod N) + (q1 : ZMod N) * (d : ZMod N)) = 0 := by
        have hy : (y : ZMod N) = (r1 : ZMod N) + (q1 : ZMod N) * (d : ZMod N) := by
          rw [← hqr1]
          push_cast
          ring
        rw [← hy, ← Nat.cast_add, hxy, ZMod.natCast_self]
      have hneg : (x : ZMod N) = -((r1 : ZMod N) + (q1 : ZMod N) * (d : ZMod N)) :=
        eq_neg_of_add_eq_zero_left hcast
      rw [hneg]
      ring
    else
      have hsum : (q + q1) * d + (r + r1) = Q * d + R := by
        have hxy : x + y = N := by omega
        calc (q + q1) * d + (r + r1)
            = (q * d + r) + (q1 * d + r1) := by ring
          _ = x + y := by rw [hqr, hqr1]
          _ = N := hxy
          _ = Q * d + R := hN
      have hqsum_lt : q + q1 < Q := by
        by_contra hge
        have hge' : Q ≤ q + q1 := by omega
        have hmul0 : Q * d ≤ (q + q1) * d := Nat.mul_le_mul_right d hge'
        have hqeq : q + q1 = Q := by
          by_contra hne
          have hgt : Q + 1 ≤ q + q1 := by omega
          have hmul : (Q + 1) * d ≤ (q + q1) * d := Nat.mul_le_mul_right d hgt
          have hexp : (Q + 1) * d = Q * d + d := by ring
          omega
        have hmul_eq : (q + q1) * d = Q * d := by rw [hqeq]
        omega
      have hqsum_eq : q + q1 + 1 = Q := by
        by_contra hne
        have hle : q + q1 + 2 ≤ Q := by omega
        have hmul : (q + q1 + 2) * d ≤ Q * d := Nat.mul_le_mul_right d hle
        have hexp : (q + q1 + 2) * d = (q + q1) * d + d + d := by ring
        omega
      have hrr1_eq : r + r1 = d + R := by
        have hmul : (q + q1) * d + d = Q * d := by
          calc (q + q1) * d + d = (q + q1 + 1) * d := by ring
            _ = Q * d := by rw [hqsum_eq]
        omega
      have h3 : (q1 + 1) + (d - r1) ≤ k := by
        have hq1 : q1 + 1 ≤ Q := by linarith [hqsum_eq]
        have hr1_le : r1 ≤ d := Nat.le_of_lt hr1lt
        have hr1_ge : R + 1 ≤ r1 := by linarith [hrr1_eq, hrlt]
        omega
      refine ⟨d - r1, q1 + 1, by omega, Or.inl ?_⟩
      rw [← hxz, hb]
      have hxy : x + y = N := by omega
      have hnat : x + (q1 + 1) * d = (d - r1) + N := by
        have hstep : (q1 + 1) * d = q1 * d + d := by ring
        omega
      have hcast : (x : ZMod N) + ((q1 + 1 : ℕ) : ZMod N) * (d : ZMod N) =
          ((d - r1 : ℕ) : ZMod N) := by
        have hcast' : ((x + (q1 + 1) * d : ℕ) : ZMod N) = (((d - r1) + N : ℕ) : ZMod N) := by
          rw [hnat]
        push_cast at hcast'
        simpa [ZMod.natCast_self] using hcast'
      have hx_eq : (x : ZMod N) = ((d - r1 : ℕ) : ZMod N) - ((q1 + 1 : ℕ) : ZMod N) * (d : ZMod N) :=
        eq_sub_of_add_eq hcast
      rw [hx_eq]
      push_cast
      ring

private lemma fam1_not_in_ball (s : ℕ) (hs : 1 ≤ s) :
    let N : ℕ := 18 * s ^ 2 + 11 * s + 1
    let b : ℕ := 18 * s ^ 2 + 5 * s - 1
    let k : ℕ := 4 * s
    ¬ ∃ m n : ℕ, m + n ≤ k - 1 ∧
      (((k : ZMod N) = (m : ZMod N) + (n : ZMod N) * (b : ZMod N)) ∨
       ((k : ZMod N) = -(m : ZMod N) + (n : ZMod N) * (b : ZMod N)) ∨
       ((k : ZMod N) = (m : ZMod N) - (n : ZMod N) * (b : ZMod N))) := by
  intro N b k
  rintro ⟨m, n, hmn, hcase⟩
  have hbd : b + (6 * s + 2) = N := by
    dsimp [N, b]
    have : 1 ≤ 18 * s ^ 2 + 5 * s := by nlinarith
    omega
  have hb : (b : ZMod N) = -((6 * s + 2 : ℕ) : ZMod N) := by
    have : (b : ZMod N) + ((6 * s + 2 : ℕ) : ZMod N) = 0 := by
      rw [← Nat.cast_add, hbd, ZMod.natCast_self]
    exact eq_neg_of_add_eq_zero_left this
  have hN : (N : ℤ) = 18 * (s : ℤ) ^ 2 + 11 * (s : ℤ) + 1 := by dsimp [N]
  have hk : (k : ℤ) = 4 * (s : ℤ) := by dsimp [k]
  have hmnz : (m : ℤ) + (n : ℤ) ≤ 4 * (s : ℤ) - 1 := by omega
  have hs' : (1 : ℤ) ≤ s := by omega
  rcases hcase with h1 | h2 | h3
  · have h1' : (((k : ℤ) : ZMod N)) = (((m : ℤ) - (n : ℤ) * (6 * (s : ℤ) + 2) : ℤ) : ZMod N) := by
      rw [hb] at h1
      push_cast
      rw [h1]
      push_cast
      ring
    rcases int_dvd_of_zmod_eq h1' with ⟨t, ht⟩
    have ht0 : t ≠ 0 := by intro h; subst h; nlinarith
    have ht1 : t ≠ 1 := by
      intro h; subst h
      by_cases hn : (n : ℤ) ≤ 3 * (s : ℤ)
      · nlinarith
      · have hn' : 3 * (s : ℤ) + 1 ≤ (n : ℤ) := by omega
        nlinarith
    have htge2 : ¬ (2 ≤ t) := by intro h; nlinarith
    have htle : ¬ (t ≤ -1) := by intro h; nlinarith
    omega
  · have h2' : (((k : ℤ) : ZMod N)) = ((-(m : ℤ) - (n : ℤ) * (6 * (s : ℤ) + 2) : ℤ) : ZMod N) := by
      rw [hb] at h2
      push_cast
      rw [h2]
      push_cast
      ring
    rcases int_dvd_of_zmod_eq h2' with ⟨t, ht⟩
    have ht0 : t ≠ 0 := by intro h; subst h; nlinarith
    have ht1 : t ≠ 1 := by
      intro h; subst h
      by_cases hn : (n : ℤ) ≤ 3 * (s : ℤ)
      · nlinarith
      · have hn' : 3 * (s : ℤ) + 1 ≤ (n : ℤ) := by omega
        nlinarith
    have htge2 : ¬ (2 ≤ t) := by intro h; nlinarith
    have htle : ¬ (t ≤ -1) := by intro h; nlinarith
    omega
  · have h3' : (((k : ℤ) : ZMod N)) = (((m : ℤ) + (n : ℤ) * (6 * (s : ℤ) + 2) : ℤ) : ZMod N) := by
      rw [hb] at h3
      push_cast
      rw [h3]
      push_cast
      ring
    rcases int_dvd_of_zmod_eq h3' with ⟨t, ht⟩
    have ht0 : t ≠ 0 := by
      intro h; subst h
      by_cases hn : (n : ℤ) = 0
      · nlinarith
      · have hn' : 1 ≤ (n : ℤ) := by omega
        nlinarith
    have htm1 : t ≠ -1 := by
      intro h; subst h
      by_cases hn : (n : ℤ) ≤ 3 * (s : ℤ)
      · nlinarith
      · by_cases hn2 : (n : ℤ) = 3 * (s : ℤ) + 1
        · nlinarith
        · have hn3 : 3 * (s : ℤ) + 2 ≤ (n : ℤ) := by omega
          nlinarith
    have htle2 : ¬ (t ≤ -2) := by intro h; nlinarith
    have htge1 : ¬ (1 ≤ t) := by intro h; nlinarith
    omega

private lemma fam2_not_in_ball (s : ℕ) :
    let N : ℕ := 18 * s ^ 2 + 29 * s + 11
    let b : ℕ := 18 * s ^ 2 + 23 * s + 7
    let k : ℕ := 4 * s + 2
    ¬ ∃ m n : ℕ, m + n ≤ k - 1 ∧
      (((k : ZMod N) = (m : ZMod N) + (n : ZMod N) * (b : ZMod N)) ∨
       ((k : ZMod N) = -(m : ZMod N) + (n : ZMod N) * (b : ZMod N)) ∨
       ((k : ZMod N) = (m : ZMod N) - (n : ZMod N) * (b : ZMod N))) := by
  intro N b k
  rintro ⟨m, n, hmn, hcase⟩
  have hbd : b + (6 * s + 4) = N := by dsimp [N, b]; omega
  have hb : (b : ZMod N) = -((6 * s + 4 : ℕ) : ZMod N) := by
    have : (b : ZMod N) + ((6 * s + 4 : ℕ) : ZMod N) = 0 := by
      rw [← Nat.cast_add, hbd, ZMod.natCast_self]
    exact eq_neg_of_add_eq_zero_left this
  have hN : (N : ℤ) = 18 * (s : ℤ) ^ 2 + 29 * (s : ℤ) + 11 := by dsimp [N]
  have hk : (k : ℤ) = 4 * (s : ℤ) + 2 := by dsimp [k]
  have hmnz : (m : ℤ) + (n : ℤ) ≤ 4 * (s : ℤ) + 1 := by omega
  rcases hcase with h1 | h2 | h3
  · have h1' : (((k : ℤ) : ZMod N)) = (((m : ℤ) - (n : ℤ) * (6 * (s : ℤ) + 4) : ℤ) : ZMod N) := by
      rw [hb] at h1
      push_cast
      rw [h1]
      push_cast
      ring
    rcases int_dvd_of_zmod_eq h1' with ⟨t, ht⟩
    have ht0 : t ≠ 0 := by intro h; subst h; nlinarith
    have ht1 : t ≠ 1 := by
      intro h; subst h
      by_cases hn : (n : ℤ) ≤ 3 * (s : ℤ) + 2
      · nlinarith
      · have hn' : 3 * (s : ℤ) + 3 ≤ (n : ℤ) := by omega
        nlinarith
    have htge2 : ¬ (2 ≤ t) := by intro h; nlinarith
    have htle : ¬ (t ≤ -1) := by intro h; nlinarith
    omega
  · have h2' : (((k : ℤ) : ZMod N)) = ((-(m : ℤ) - (n : ℤ) * (6 * (s : ℤ) + 4) : ℤ) : ZMod N) := by
      rw [hb] at h2
      push_cast
      rw [h2]
      push_cast
      ring
    rcases int_dvd_of_zmod_eq h2' with ⟨t, ht⟩
    have ht0 : t ≠ 0 := by intro h; subst h; nlinarith
    have ht1 : t ≠ 1 := by
      intro h; subst h
      by_cases hn : (n : ℤ) ≤ 3 * (s : ℤ) + 2
      · nlinarith
      · have hn' : 3 * (s : ℤ) + 3 ≤ (n : ℤ) := by omega
        nlinarith
    have htge2 : ¬ (2 ≤ t) := by intro h; nlinarith
    have htle : ¬ (t ≤ -1) := by intro h; nlinarith
    omega
  · have h3' : (((k : ℤ) : ZMod N)) = (((m : ℤ) + (n : ℤ) * (6 * (s : ℤ) + 4) : ℤ) : ZMod N) := by
      rw [hb] at h3
      push_cast
      rw [h3]
      push_cast
      ring
    rcases int_dvd_of_zmod_eq h3' with ⟨t, ht⟩
    have ht0 : t ≠ 0 := by
      intro h; subst h
      by_cases hn : (n : ℤ) = 0
      · nlinarith
      · have hn' : 1 ≤ (n : ℤ) := by omega
        nlinarith
    have htm1 : t ≠ -1 := by
      intro h; subst h
      by_cases hn : (n : ℤ) ≤ 3 * (s : ℤ) + 2
      · nlinarith
      · by_cases hn2 : (n : ℤ) = 3 * (s : ℤ) + 3
        · nlinarith
        · have hn3 : 3 * (s : ℤ) + 4 ≤ (n : ℤ) := by omega
          nlinarith
    have htle2 : ¬ (t ≤ -2) := by intro h; nlinarith
    have htge1 : ¬ (1 ≤ t) := by intro h; nlinarith
    omega

theorem wishpool_solution : wishpool_target_prop := by
  constructor
  · intro s hs
    refine ⟨?_, ?_, ?_, ⟨((4 * s : ℕ) : ZMod (18 * s ^ 2 + 11 * s + 1)), fam1_not_in_ball s hs⟩⟩
    · have : 1 ≤ s ^ 2 := by nlinarith
      omega
    · have : 1 ≤ s ^ 2 := by nlinarith
      omega
    · intro z
      exact cover_general
        (d := 6 * s + 2) (Q := 3 * s) (R := 5 * s + 1)
        (by
          have hsq : 1 ≤ 18 * s ^ 2 + 5 * s := by nlinarith
          omega)
        (by omega) (by nlinarith) (by ring) (by omega) (by omega) (by omega) z
  · intro s
    refine ⟨?_, ?_, ?_, ⟨((4 * s + 2 : ℕ) : ZMod (18 * s ^ 2 + 29 * s + 11)), fam2_not_in_ball s⟩⟩
    · nlinarith
    · nlinarith
    · intro z
      exact cover_general
        (d := 6 * s + 4) (Q := 3 * s + 2) (R := 5 * s + 3)
        (by omega) (by omega) (by nlinarith) (by ring) (by omega) (by omega) (by omega) z
