import Target

theorem list_multinomial_pos (l : List Nat) : 0 < l.multinomial := by
  induction l with
  | nil =>
    simp [List.multinomial, Finsupp.multinomial]
  | cons x l ih =>
    rw [List.multinomial_cons]
    exact Nat.mul_pos (Nat.choose_pos (Nat.le_add_right _ _)) ih

theorem sum_eq_zero_of_filter_eq_nil :
    ∀ l : List Nat, l.filter (· ≠ 0) = [] → l.sum = 0
  | [], _ => rfl
  | x :: l, h => by
    by_cases hx : x = 0
    · subst hx
      simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false,
        Bool.false_eq_true, ↓reduceIte] at h
      simpa using sum_eq_zero_of_filter_eq_nil l h
    · simp [List.filter_cons, hx] at h

theorem multinomial_eq_one_of_filter_nil :
    ∀ l : List Nat, l.filter (· ≠ 0) = [] → l.multinomial = 1
  | [], _ => by simp [List.multinomial, Finsupp.multinomial]
  | x :: l, h => by
    by_cases hx : x = 0
    · subst hx
      simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false,
        Bool.false_eq_true, ↓reduceIte] at h
      have hs : l.sum = 0 := sum_eq_zero_of_filter_eq_nil l h
      rw [List.multinomial_cons, hs]
      simp [multinomial_eq_one_of_filter_nil l h]
    · simp [List.filter_cons, hx] at h

theorem filter_ne_zero_length_le_one_of_multinomial_eq_one :
    ∀ l : List Nat, l.multinomial = 1 → (l.filter (· ≠ 0)).length ≤ 1
  | [], _ => by simp
  | x :: l, h => by
    rw [List.multinomial_cons] at h
    have hpos := list_multinomial_pos l
    have hcpos : 0 < Nat.choose (x + l.sum) x := Nat.choose_pos (Nat.le_add_right _ _)
    have hmul : Nat.choose (x + l.sum) x = 1 ∧ l.multinomial = 1 := by
      constructor
      · have : Nat.choose (x + l.sum) x ∣ 1 := by
          exact ⟨l.multinomial, h.symm⟩
        exact Nat.eq_one_of_dvd_one this
      · have : l.multinomial ∣ 1 := ⟨Nat.choose (x + l.sum) x, by rw [← h, mul_comm]⟩
        exact Nat.eq_one_of_dvd_one this
    have ih := filter_ne_zero_length_le_one_of_multinomial_eq_one l hmul.2
    have hch := (Nat.choose_eq_one_iff (n := x + l.sum) (k := x)).mp hmul.1
    by_cases hx : x = 0
    · subst hx
      simpa using ih
    · have hsum : l.sum = 0 := by
        rcases hch with h0 | heq
        · exact (hx h0).elim
        · omega
      have hnil : l.filter (· ≠ 0) = [] := by
        -- sum zero implies no nonzero entries
        have : ∀ t : List Nat, t.sum = 0 → t.filter (· ≠ 0) = [] := by
          intro t
          induction t with
          | nil => intro _; rfl
          | cons y t iht =>
            intro hs
            have hy : y = 0 := by
              simp only [List.sum_cons] at hs
              omega
            subst hy
            simp only [List.sum_cons, Nat.zero_add] at hs
            simpa using iht hs
        exact this l hsum
      rw [List.filter_cons_of_pos (by simp [hx]), hnil]
      simp

theorem multinomial_eq_one_of_filter_length_le_one :
    ∀ l : List Nat, (l.filter (· ≠ 0)).length ≤ 1 → l.multinomial = 1
  | [], _ => by simp [List.multinomial, Finsupp.multinomial]
  | x :: l, h => by
    rw [List.multinomial_cons]
    by_cases hx : x = 0
    · subst hx
      have h' : (l.filter (· ≠ 0)).length ≤ 1 := by simpa using h
      have ih := multinomial_eq_one_of_filter_length_le_one l h'
      simp [ih]
    · have hnil : l.filter (· ≠ 0) = [] := by
        rw [List.filter_cons_of_pos (by simp [hx])] at h
        simp only [List.length_cons] at h
        exact List.eq_nil_of_length_eq_zero (by omega)
      have hs : l.sum = 0 := sum_eq_zero_of_filter_eq_nil l hnil
      have hm : l.multinomial = 1 := multinomial_eq_one_of_filter_nil l hnil
      rw [hs, hm]
      simp

theorem wishpool_solution : wishpool_target_prop := by
  intro n
  constructor
  · intro h
    exact filter_ne_zero_length_le_one_of_multinomial_eq_one _ h
  · intro h
    exact multinomial_eq_one_of_filter_length_le_one _ h
