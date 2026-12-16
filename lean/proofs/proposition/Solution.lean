-- trureturing-ref: 79be5b8ce417b207f81ce357891be05a8fca7144
--
-- The ordinary-row factorization and upper-circle argument adapt
-- DelannoySquareRoots.lean from TrureTuring, Copyright 2026 The Omega Institute.
-- Those portions are licensed under Apache-2.0. See LICENSE at the repository root.
-- https://www.apache.org/licenses/LICENSE-2.0

import Target
import Mathlib
import D5.S1.Recurrence.Algebraic.DelannoySquareRoots

open Finset


private def multCount (d a b : ℕ) : ℕ :=
  (d+a+b).choose d * (a+b).choose a

-- The first letter either uses a diagonal, an east step or a north step.
private theorem multCount_first (d a b : ℕ) (h : 0 < d+a+b) :
    multCount d a b =
      (if d = 0 then 0 else multCount (d-1) a b) +
      (if a = 0 then 0 else multCount d (a-1) b) +
      (if b = 0 then 0 else multCount d a (b-1)) := by
  cases d <;> cases a <;> cases b
  all_goals simp only [Nat.succ_ne_zero, ite_false, ite_true, Nat.succ_sub_one,
    multCount, Nat.zero_add, Nat.add_zero, Nat.choose_zero_right, Nat.choose_self, one_mul, mul_one]
  all_goals try omega
  case zero.succ.succ a b =>
    rw [show a+1+(b+1) = (a+b+1)+1 by omega, Nat.choose_succ_succ']
    rw [show a+(b+1) = a+b+1 by omega, show a+1+b = a+b+1 by omega]
  case succ.zero.succ d b =>
    rw [show d+1+(b+1) = (d+b+1)+1 by omega, Nat.choose_succ_succ']
    rw [show d+(b+1) = d+b+1 by omega, show d+1+b = d+b+1 by omega]
  case succ.succ.zero d a =>
    rw [show d+1+(a+1) = (d+a+1)+1 by omega, Nat.choose_succ_succ']
    rw [show d+(a+1) = d+a+1 by omega, show d+1+a = d+a+1 by omega]
  case succ.succ.succ d a b =>
    have hs : d+1+(a+1)+(b+1) = (d+1+a+b+1)+1 := by omega
    rw [hs, Nat.choose_succ_succ' (d+1+a+b+1) d]
    rw [show d+(a+1)+(b+1) = d+1+a+b+1 by omega,
      show d+1+a+(b+1) = d+1+a+b+1 by omega,
      show d+1+(a+1)+b = d+1+a+b+1 by omega,
      show a+1+(b+1) = (a+b+1)+1 by omega, Nat.choose_succ_succ' (a+b+1) a,
      show a+(b+1) = a+b+1 by omega, show a+1+b = a+b+1 by omega]
    ring


open D5.S1.Recurrence.Algebraic.DelannoySquareRoots

private def allWords : ℕ → Finset (List Step)
  | 0 => {[]}
  | n + 1 => ((allWords n).image (Step.east :: ·) ∪
      (allWords n).image (Step.north :: ·)) ∪ (allWords n).image (Step.northeast :: ·)

private theorem mem_allWords (p : List Step) (n : ℕ) : p ∈ allWords n ↔ p.length = n := by
  induction n generalizing p with
  | zero => simp [allWords]
  | succ n ih =>
    cases p with
    | nil => simp [allWords]
    | cons a p =>
      cases a <;> simp [allWords, ih]

private theorem counts_total (w : List Step) :
    w.count Step.northeast + w.count Step.east + w.count Step.north = w.length := by
  induction w with
  | nil => simp
  | cons x w ih => cases x <;> simp <;> omega

private def wordsByCounts (d a b : ℕ) : Finset (List Step) :=
  (allWords (d+a+b)).filter (fun w =>
    w.count Step.northeast = d ∧ w.count Step.east = a ∧ w.count Step.north = b)

private theorem mem_wordsByCounts (w : List Step) (d a b : ℕ) :
    w ∈ wordsByCounts d a b ↔
    w.count Step.northeast = d ∧ w.count Step.east = a ∧ w.count Step.north = b := by
  simp only [wordsByCounts,mem_filter,mem_allWords]
  have := counts_total w
  omega

private theorem cons_images_disjoint (a b : Step) (s t : Finset (List Step)) (h : a ≠ b) :
    Disjoint (s.image (a :: ·)) (t.image (b :: ·)) := by
  rw [disjoint_left]
  intro _ hs ht
  obtain ⟨u,_,rfl⟩ := mem_image.mp hs
  obtain ⟨v,_,he⟩ := mem_image.mp ht
  exact h (List.cons.inj he).1.symm

private theorem words_card_succ (d a b : ℕ) (h : 0 < d+a+b) :
    (wordsByCounts d a b).card =
      (if d = 0 then 0 else (wordsByCounts (d-1) a b).card) +
      (if a = 0 then 0 else (wordsByCounts d (a-1) b).card) +
      (if b = 0 then 0 else (wordsByCounts d a (b-1)).card) := by
  let D := if d = 0 then ∅ else wordsByCounts (d-1) a b
  let A := if a = 0 then ∅ else wordsByCounts d (a-1) b
  let B := if b = 0 then ∅ else wordsByCounts d a (b-1)
  have hd (w : List Step) : w ∈ D ↔
      d ≠ 0 ∧ w.count Step.northeast = d-1 ∧ w.count Step.east = a ∧ w.count Step.north = b := by
    by_cases hd : d = 0 <;> simp [D,hd,mem_wordsByCounts]
  have ha (w : List Step) : w ∈ A ↔
      a ≠ 0 ∧ w.count Step.northeast = d ∧ w.count Step.east = a-1 ∧ w.count Step.north = b := by
    by_cases ha : a = 0 <;> simp [A,ha,mem_wordsByCounts]
  have hb (w : List Step) : w ∈ B ↔
      b ≠ 0 ∧ w.count Step.northeast = d ∧ w.count Step.east = a ∧ w.count Step.north = b-1 := by
    by_cases hb : b = 0 <;> simp [B,hb,mem_wordsByCounts]
  have he : wordsByCounts d a b = ((D.image (Step.northeast :: ·)) ∪
      (A.image (Step.east :: ·))) ∪ (B.image (Step.north :: ·)) := by
    ext p
    rw [mem_wordsByCounts]
    cases p with
    | nil =>
      simp only [List.count_nil,mem_union,mem_image,List.cons_ne_nil,and_false,
          exists_false,or_false]
      simp
      omega
    | cons s p =>
      cases s <;> simp [hd,ha,hb] <;> omega
  rw [he,card_union_of_disjoint (disjoint_union_left.mpr
      ⟨cons_images_disjoint _ _ _ _ (by decide),cons_images_disjoint _ _ _ _ (by decide)⟩),
    card_union_of_disjoint (cons_images_disjoint _ _ _ _ (by decide))]
  have hi (s : Step) : Function.Injective (fun l : List Step => s :: l) :=
    fun _ _ he => (List.cons.inj he).2
  simp only [card_image_of_injective _ (hi _)]
  have hD : D.card = if d = 0 then 0 else (wordsByCounts (d-1) a b).card := by
    by_cases he : d = 0 <;> simp [D,he]
  have hA : A.card = if a = 0 then 0 else (wordsByCounts d (a-1) b).card := by
    by_cases he : a = 0 <;> simp [A,he]
  have hB : B.card = if b = 0 then 0 else (wordsByCounts d a (b-1)).card := by
    by_cases he : b = 0 <;> simp [B,he]
  rw [hD,hA,hB]

private theorem words_card (d a b : ℕ) : (wordsByCounts d a b).card = multCount d a b := by
  suffices H : ∀ t : ℕ, ∀ d a b, d+a+b = t →
      (wordsByCounts d a b).card = multCount d a b by exact H _ d a b rfl
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro d a b htotal
    by_cases ht : t = 0
    · have hd : d = 0 := by omega
      have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      have he : wordsByCounts 0 0 0 = {[]} := by
        ext w
        simp only [wordsByCounts, Nat.zero_add, allWords, mem_filter, mem_singleton]
        constructor
        · exact And.left
        · rintro rfl
          simp
      simp [hd,ha,hb,he,multCount]
    rw [words_card_succ _ _ _ (by omega),multCount_first _ _ _ (by omega)]
    congr 1
    · congr 1
      · split
        · rfl
        · exact ih _ (by omega) _ _ _ rfl
      · split
        · rfl
        · exact ih _ (by omega) _ _ _ rfl
    · split
      · rfl
      · exact ih _ (by omega) _ _ _ rfl


private theorem endpoint_eq_counts (w : List Step) :
    (endpoint w).1 = w.count Step.east + w.count Step.northeast ∧
    (endpoint w).2 = w.count Step.north + w.count Step.northeast := by
  induction w with
  | nil => simp [endpoint]
  | cons s w ih =>
    cases s <;> simp [endpoint,ih.1,ih.2] <;> omega

private theorem delannoy_as_binomials (n k : ℕ) (hk : k ≤ n) :
    delannoy n k = delannoyPathCount (n-k) k := by
  let s := (paths n).filter (fun w => (endpoint w).2 = k)
  let H := Finset.range (min (n-k) k + 1)
  let dcount : List Step → ℕ := fun w => w.count Step.northeast
  have hprop (w : List Step) (hw : w ∈ s) :
      (endpoint w).1 = n-k ∧ (endpoint w).2 = k := by
    have hw' := Finset.mem_filter.mp hw
    have hp := source_correspondence.1 n w |>.mp hw'.1
    omega
  have hmem (w : List Step) (hw : w ∈ s) : dcount w ∈ H := by
    have hp := hprop w hw
    have h := endpoint_eq_counts w
    simp only [H,dcount,mem_range]
    omega
  have he (d : ℕ) (hd : d ∈ H) :
      s.filter (fun w => dcount w = d) = wordsByCounts d (n-k-d) (k-d) := by
    have hdd : d ≤ n-k ∧ d ≤ k := by simp [H] at hd; omega
    ext w
    rw [mem_filter,mem_wordsByCounts]
    have h := endpoint_eq_counts w
    constructor
    · rintro ⟨hw,hw'⟩
      change w.count Step.northeast = d at hw'
      have hp := hprop w hw
      omega
    · intro hw
      refine ⟨mem_filter.mpr ⟨?_,?_⟩,hw.1⟩
      · apply (source_correspondence.1 n w).mpr
        omega
      · omega
  change s.card = _
  rw [card_eq_sum_card_fiberwise (s:=s) (t:=H) (f:=dcount) hmem]
  apply sum_congr rfl
  intro d hd
  rw [he d hd,words_card]
  have hdd : d ≤ n-k ∧ d ≤ k := by simp [H] at hd; omega
  unfold multCount
  rw [show d+(n-k-d)+(k-d) = n-k+k-d by omega,
    show n-k-d+(k-d) = n-k+k-2*d by omega]

private theorem squaredRow_agrees (n : ℕ) (z : ℂ) :
    (squareRow n).eval₂ (Int.castRingHom ℂ) z = _root_.squaredRow n z := by
  unfold squareRow _root_.squaredRow
  rw [Polynomial.eval₂_finsetSum]
  apply sum_congr rfl
  intro k hk
  rw [Polynomial.eval₂_mul,Polynomial.eval₂_C,Polynomial.eval₂_pow,Polynomial.eval₂_X]
  push_cast
  congr 1
  unfold squareEntry squaredEntry
  apply congrArg (fun n : ℕ => (n : ℂ))
  apply sum_congr rfl
  intro j hj
  have h := mem_Icc.mp hj
  simp [delannoyEntry, h.1, h.2, delannoy_as_binomials]


private theorem ordered_preimages (m : ℕ) (a b : ℝ) (f : ℝ → ℝ) (levels : Fin m → ℝ)
    (hab : a ≤ b) (hf : ContinuousOn f (Set.Icc a b)) (hlevels : StrictMono levels)
    (hinside : ∀ i, levels i ∈ Set.Ioo (f a) (f b)) :
    ∃ samples : Fin m → ℝ, StrictMono samples ∧
      ∀ i, samples i ∈ Set.Ioo a b ∧ f (samples i) = levels i := by
  induction m generalizing a b with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨x,hx,hfx⟩ := intermediate_value_Ioo hab hf (hinside 0)
    have hs : Set.Icc x b ⊆ Set.Icc a b := fun _ h => ⟨hx.1.le.trans h.1,h.2⟩
    obtain ⟨tail,ht,htail⟩ := ih x b (fun i => levels i.succ) hx.2.le (hf.mono hs)
      (hlevels.comp Fin.strictMono_succ) (fun i => ⟨hfx.symm ▸ hlevels (Fin.succ_pos i),
        (hinside i.succ).2⟩)
    refine ⟨Fin.cons x tail, Fin.strictMono_cons.mpr ⟨fun i => (htail i).1.1,ht⟩,?_⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using And.intro hx hfx
    · have h := htail j
      simpa using And.intro (And.intro (hx.1.trans h.1.1) h.1.2 : tail j ∈ Set.Ioo a b) h.2

private theorem disjoint_sign_intervals {n : ℕ} (f : ℝ → ℝ)
    (hf : Continuous f) (s : Fin (n+1) → ℝ) (hs : StrictMono s)
    (hopp : ∀ i : Fin n, f (s i.castSucc) * f (s i.succ) < 0) :
    ∃ r : Fin n → ℝ, StrictMono r ∧
      ∀ i, r i ∈ Set.Ioo (s i.castSucc) (s i.succ) ∧ f (r i) = 0 := by
  have hex (i : Fin n) : ∃ x ∈ Set.Ioo (s i.castSucc) (s i.succ), f x = 0 := by
    have hstep : s i.castSucc ≤ s i.succ := (hs (by simp)).le
    have h := mul_neg_iff.mp (hopp i)
    rcases h with h | h
    · exact intermediate_value_Ioo' hstep hf.continuousOn ⟨h.2,h.1⟩
    · exact intermediate_value_Ioo hstep hf.continuousOn ⟨h.1,h.2⟩
  choose r hr hroot using hex
  refine ⟨r,?_,fun i => ⟨hr i,hroot i⟩⟩
  intro i j hij
  have hh : i.succ ≤ j.castSucc := by
    change i.val + 1 ≤ j.val
    exact hij
  exact (hr i).2.trans_le ((hs.monotone hh).trans (hr j).1.le)


private noncomputable def realSquare (n : ℕ) (y : ℝ) :=
  (squareRow n).eval₂ (Int.castRingHom ℝ) (-y)

private theorem ofReal_realSquare (n : ℕ) (y : ℝ) :
    (realSquare n y : ℂ) = (squareRow n).eval₂ (Int.castRingHom ℂ) (-(y : ℂ)) := by
  simp [realSquare, squareRow, Polynomial.eval₂_finsetSum]

private theorem circle_sign_samples (n : ℕ) (z : Fin n → ℝ)
    (hz : ∀ i, 0 < z i) (hthreshold : ∀ i, z i ≠ Real.sqrt 2 - 1)
    (hfacC : ∀ w : ℂ, (ordinaryRow n).eval₂ (Int.castRingHom ℂ) (-w) =
      (-1) ^ n * ∏ i, (w - (z i : ℂ))) :
    let N := (univ.filter fun i : Fin n => Real.sqrt 2 - 1 < z i).card
    ∃ s : Fin (N+1) → ℝ, StrictMono s ∧
      (∀ j, 3 - 2 * Real.sqrt 2 < s j ∧ s j < 3 + 2 * Real.sqrt 2) ∧
      ∀ j, 0 < (-1 : ℝ)^j.val * realSquare n (s j) := by
  classical

  let u : ℝ → ℂ := fun t => ⟨-1 + Real.sqrt 2 * Real.cos t,
    Real.sqrt 2 * Real.sin t⟩
  let N : ℕ := (univ.filter fun i : Fin n => Real.sqrt 2 - 1 < z i).card
  let ψ : ℝ → ℝ := fun t => ∑ i : Fin n, Complex.arg (u t - (z i : ℂ)) -
    (n + 1 : ℝ) * Complex.arg (u t)
  have hsqrt : 1 < Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hucont : Continuous u := by
    have he : u = fun t => ((-1 + Real.sqrt 2 * Real.cos t : ℝ) : ℂ) +
        (Real.sqrt 2 * Real.sin t : ℝ) * Complex.I := by
      funext t
      apply Complex.ext <;> simp only [u, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, sub_self, add_zero, zero_add]
    rw [he]
    fun_prop
  have him : ∀ t ∈ Set.Icc (0 : ℝ) Real.pi, 0 ≤ (u t).im := by
    intro t ht
    exact mul_nonneg (Real.sqrt_nonneg 2) (Real.sin_nonneg_of_mem_Icc ht)
  have himpos : ∀ t ∈ Set.Ioo (0 : ℝ) Real.pi, 0 < (u t).im := by
    intro t ht
    exact mul_pos (by positivity) (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2)
  have hune : ∀ (r : ℝ), 0 ≤ r → r ≠ Real.sqrt 2 - 1 →
      ∀ t ∈ Set.Icc (0 : ℝ) Real.pi, u t - (r : ℂ) ≠ 0 := by
    intro r hr hrt t ht he
    have heR := congrArg Complex.re he
    have heI := congrArg Complex.im he
    by_cases ht0 : t = 0
    · simp [u, ht0] at heR
      exact hrt (by linarith)
    by_cases htp : t = Real.pi
    · simp [u, htp] at heR
      linarith
    have hp := himpos t ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0),
      lt_of_le_of_ne ht.2 htp⟩
    exact hp.ne' (by simpa using heI)
  have hunonzero : ∀ t ∈ Set.Icc (0 : ℝ) Real.pi, u t ≠ 0 := by
    intro t ht
    simpa using hune 0 le_rfl (by linarith) t ht
  have hargcont : ∀ (r : ℝ), 0 ≤ r → r ≠ Real.sqrt 2 - 1 →
      ContinuousOn (fun t => Complex.arg (u t - (r : ℂ))) (Set.Icc 0 Real.pi) := by
    intro r hr hrt
    have hf : Continuous (fun t => u t - (r : ℂ)) := hucont.sub continuous_const
    have hc : ContinuousOn (fun t => Real.arccos ((u t - (r : ℂ)).re /
        ‖u t - (r : ℂ)‖)) (Set.Icc 0 Real.pi) :=
      Real.continuous_arccos.comp_continuousOn
        ((Complex.continuous_re.comp hf).continuousOn.div hf.norm.continuousOn
          (fun t ht => norm_ne_zero_iff.mpr (hune r hr hrt t ht)))
    apply hc.congr
    intro t ht
    exact (Complex.arg_of_im_nonneg_of_ne_zero (by simpa using him t ht)
      (hune r hr hrt t ht))
  have hψcont : ContinuousOn ψ (Set.Icc 0 Real.pi) := by
    apply ContinuousOn.sub
    · exact continuousOn_finsetSum _ (fun i _ => hargcont (z i) (hz i).le (hthreshold i))
    · have hc := hargcont 0 le_rfl (by linarith)
      simpa using hc.const_mul (n + 1 : ℝ)
  have hψzero : ψ 0 = (N : ℝ) * Real.pi := by
    have hargs : ∀ i : Fin n, Complex.arg (u 0 - (z i : ℂ)) =
        if Real.sqrt 2 - 1 < z i then Real.pi else 0 := by
      intro i
      by_cases hi : Real.sqrt 2 - 1 < z i
      · rw [if_pos hi]
        apply Complex.arg_eq_pi_iff.mpr
        simp only [u, Real.cos_zero, Real.sin_zero, mul_one, mul_zero,
          Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
        exact ⟨by linarith, by simp⟩
      · rw [if_neg hi]
        apply Complex.arg_eq_zero_iff.mpr
        simp only [u, Real.cos_zero, Real.sin_zero, mul_one, mul_zero,
          Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
        exact ⟨by linarith [le_of_not_gt hi], by simp⟩
    have harg0 : Complex.arg (u 0) = 0 := by
      apply Complex.arg_eq_zero_iff.mpr
      simpa [u] using And.intro (show 0 ≤ -1 + Real.sqrt 2 by linarith) rfl
    dsimp only [ψ]
    rw [harg0, mul_zero, sub_zero]
    simp_rw [hargs]
    simp [N, sum_ite]
  have hψpi : ψ Real.pi = -Real.pi := by
    have hargs : ∀ i : Fin n, Complex.arg (u Real.pi - (z i : ℂ)) = Real.pi := by
      intro i
      apply Complex.arg_eq_pi_iff.mpr
      simp only [u, Real.cos_pi, Real.sin_pi, mul_neg_one, mul_zero,
        Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
      exact ⟨by linarith [hz i], by simp⟩
    have hargpi : Complex.arg (u Real.pi) = Real.pi := by
      apply Complex.arg_eq_pi_iff.mpr
      simp only [u, Real.cos_pi, Real.sin_pi, mul_neg_one, mul_zero]
      exact ⟨by linarith, by trivial⟩
    dsimp only [ψ]
    simp_rw [hargs]
    rw [hargpi]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

  let level : Fin (N+1) → ℝ := fun j => ((j.val : ℝ) - 1/2) * Real.pi
  have hlevel : StrictMono level := by
    intro i j h
    have hj : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast (show i.val < j.val from h)
    exact mul_lt_mul_of_pos_right (sub_lt_sub_right hj _) Real.pi_pos
  let f : ℝ → ℝ := fun t => ψ (Real.pi-t)
  have hfcont : ContinuousOn f (Set.Icc 0 Real.pi) :=
    hψcont.comp (by fun_prop) (fun t ht => ⟨by linarith [ht.2],by linarith [ht.1]⟩)
  have hlevel_bounds (j : Fin (N+1)) : level j ∈ Set.Ioo (f 0) (f Real.pi) := by
    have hj : (j.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Nat.le_of_lt_succ j.isLt)
    have j0 : (0 : ℝ) ≤ j.val := by positivity
    simp only [f, sub_zero, sub_self, hψpi, hψzero, level]
    constructor
    · have h := mul_lt_mul_of_pos_right (show (-1:ℝ) < j.val - 1/2 by linarith) Real.pi_pos
      simpa using h
    · exact mul_lt_mul_of_pos_right (by linarith) Real.pi_pos
  obtain ⟨q,hq,hpre⟩ := ordered_preimages (N+1) 0 Real.pi f level Real.pi_pos.le hfcont
    hlevel hlevel_bounds
  let t : Fin (N+1) → ℝ := fun j => Real.pi - q j
  have ht (j : Fin (N+1)) : t j ∈ Set.Ioo 0 Real.pi := by
    have h := (hpre j).1
    exact ⟨by dsimp [t]; linarith [h.2],by dsimp [t]; linarith [h.1]⟩
  have hphase (j : Fin (N+1)) : ψ (t j) = level j := (hpre j).2
  have htanti : StrictAnti t := by
    intro i j hij
    exact sub_lt_sub_left (hq hij) _
  have hpolarAt (j : Fin (N+1)) :
      ((ordinaryRow n).eval₂ (Int.castRingHom ℂ) (-u (t j)) /
        u (t j) ^ (n + 1)).im =
      (-1 : ℝ)^n *
      ((∏ i : Fin n, ‖u (t j) - (z i : ℂ)‖ : ℝ) / ‖u (t j)‖ ^ (n + 1)) *
      (-(-1 : ℝ)^j.val) := by

    let w := u (t j)
    have hw : w ≠ 0 := hunonzero _ (Set.Ioo_subset_Icc_self (ht j))
    have hpolar : (ordinaryRow n).eval₂ (Int.castRingHom ℂ) (-w) / w ^ (n + 1) =
        (-1) ^ n * ((∏ i : Fin n, ‖w - (z i : ℂ)‖ : ℝ) / ‖w‖ ^ (n + 1) : ℝ) *
          Complex.exp ((ψ (t j) : ℂ) * Complex.I) := by
      rw [hfacC]
      have he : Complex.exp ((ψ (t j) : ℂ) * Complex.I) =
          (∏ i : Fin n, Complex.exp (Complex.arg (w - (z i : ℂ)) * Complex.I)) /
            Complex.exp (Complex.arg w * Complex.I) ^ (n + 1) := by
        dsimp only [ψ]
        simp only [Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_mul,
          Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one, sub_mul,
          sum_mul, Complex.exp_sub, Complex.exp_sum]
        rw [show ((n : ℂ) + 1) * (Complex.arg w : ℂ) * Complex.I =
          (n + 1 : ℕ) * ((Complex.arg w : ℂ) * Complex.I) by push_cast; ring,
          Complex.exp_nat_mul]
      rw [he]
      have hnum : ∏ i : Fin n, (w - (z i : ℂ)) =
          ((∏ i : Fin n, ‖w - (z i : ℂ)‖ : ℝ) : ℂ) *
            ∏ i : Fin n, Complex.exp (Complex.arg (w - (z i : ℂ)) * Complex.I) := by
        rw [Complex.ofReal_prod, ← prod_mul_distrib]
        apply prod_congr rfl
        intro i _
        exact (Complex.norm_mul_exp_arg_mul_I _).symm
      have hden : w ^ (n + 1) = (‖w‖ : ℂ) ^ (n + 1) *
          Complex.exp (Complex.arg w * Complex.I) ^ (n + 1) := by
        rw [← mul_pow, Complex.norm_mul_exp_arg_mul_I]
      rw [hnum, hden]
      push_cast
      ring

    have hsin : Real.sin (ψ (t j)) = -(-1 : ℝ)^j.val := by
      rw [hphase j]
      change Real.sin (((j.val : ℝ)-1/2)*Real.pi) = _
      rw [show (((j.val : ℝ)-1/2)*Real.pi) = j.val*Real.pi-Real.pi/2 by ring,
        Real.sin_nat_mul_pi_sub, Real.sin_pi_div_two,mul_one]
    have hs : (-1 : ℂ)^n = (((-1 : ℝ)^n : ℝ) : ℂ) := by push_cast; rfl
    rw [hpolar,hs]
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      zero_mul, mul_one, add_zero, sub_zero, Complex.exp_ofReal_mul_I_im, hsin]
    rfl

  let d : ℝ → ℝ := fun r => 3 - 2 * Real.sqrt 2 * Real.cos r
  let y : ℝ → ℝ := fun r => 1 / d r
  have hnorm : ∀ r : ℝ, Complex.normSq (u r) = d r := by
    intro r
    dsimp only [u, d]
    rw [Complex.normSq_apply]
    have htrig := Real.sin_sq_add_cos_sq r
    have hs2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith
  have hdpos : ∀ r ∈ Set.Icc (0 : ℝ) Real.pi, 0 < d r := by
    intro r hr
    rw [← hnorm]
    exact Complex.normSq_pos.mpr (hunonzero r hr)
  have hrel : ∀ r : ℝ, u r + starRingEnd ℂ (u r) + u r * starRingEnd ℂ (u r) = 1 := by
    intro r
    rw [Complex.mul_conj, hnorm]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.conj_re, Complex.ofReal_re, Complex.one_re]
      dsimp only [u, d]
      ring
    · simp [Complex.add_im, u]
  have hy : ∀ r ∈ Set.Icc (0 : ℝ) Real.pi,
      (y r : ℂ) * u r * starRingEnd ℂ (u r) = 1 := by
    intro r hr
    rw [mul_assoc, Complex.mul_conj, hnorm]
    change ((1 / d r : ℝ) : ℂ) * (d r : ℂ) = 1
    rw [← Complex.ofReal_mul, one_div_mul_cancel (hdpos r hr).ne']
    rfl
  have hybounds : ∀ r ∈ Set.Ioo (0 : ℝ) Real.pi,
      3 - 2 * Real.sqrt 2 < y r ∧ y r < 3 + 2 * Real.sqrt 2 := by
    intro r hr
    have hc := Set.Ioo_subset_Icc_self hr
    have hcos1 : Real.cos r < 1 := by
      simpa using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ hc hr.1
    have hcosm : -1 < Real.cos r := by
      simpa using Real.strictAntiOn_cos hc ⟨Real.pi_pos.le, le_rfl⟩ hr.2
    have hs2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have ha : 0 < 3 - 2 * Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
    have hab : (3 - 2 * Real.sqrt 2) * (3 + 2 * Real.sqrt 2) = 1 := by nlinarith
    have hdlo : 3 - 2 * Real.sqrt 2 < d r := by dsimp [d]; nlinarith
    have hdhi : d r < 3 + 2 * Real.sqrt 2 := by dsimp [d]; nlinarith
    dsimp only [y]
    constructor
    · apply (lt_div_iff₀ (hdpos r hc)).mpr
      nlinarith [mul_lt_mul_of_pos_left hdhi ha]
    · apply (div_lt_iff₀ (hdpos r hc)).mpr
      nlinarith [mul_lt_mul_of_pos_left hdlo (show 0 < 3 + 2 * Real.sqrt 2 by positivity)]

  refine ⟨y ∘ t, ?_, fun j => hybounds _ (ht j), ?_⟩
  · intro i j hij
    have hj := Set.Ioo_subset_Icc_self (ht j)
    have hi := Set.Ioo_subset_Icc_self (ht i)
    have hh := Real.strictAntiOn_cos hj hi (htanti hij)
    exact one_div_lt_one_div_of_lt (hdpos _ hj) (by dsimp [d]; nlinarith)
  · intro j
    have hc := Set.Ioo_subset_Icc_self (ht j)
    have hw := hunonzero _ hc
    have hcw : starRingEnd ℂ (u (t j)) ≠ 0 := by simpa using hw
    have hdd := source_correspondence.2.2.2 (u (t j)) (starRingEnd ℂ (u (t j)))
      (y (t j)) hw hcw (hrel _) (hy _ hc) n
    have hconj : (ordinaryRow n).eval₂ (Int.castRingHom ℂ) (-starRingEnd ℂ (u (t j))) /
        starRingEnd ℂ (u (t j)) ^ (n + 1) =
        starRingEnd ℂ ((ordinaryRow n).eval₂ (Int.castRingHom ℂ) (-u (t j)) /
          u (t j) ^ (n + 1)) := by
      rw [hfacC,hfacC]
      simp
    have hsC : (-1 : ℂ)^n = (((-1 : ℝ)^n : ℝ) : ℂ) := by push_cast; rfl
    rw [hconj,← ofReal_realSquare,hsC] at hdd
    have himag := congrArg Complex.im hdd
    let w := u (t j)
    let C : ℝ := (∏ i : Fin n, ‖w - (z i : ℂ)‖) / ‖w‖ ^ (n + 1)
    have hC : 0 < C := by
      apply div_pos
      · exact Finset.prod_pos (fun i _ => norm_pos_iff.mpr (hune _ (hz i).le (hthreshold i) _ hc))
      · exact pow_pos (norm_pos_iff.mpr hw) _
    have hs : (-1 : ℝ)^n ≠ 0 := pow_ne_zero _ (by norm_num)
    have hp : 0 < y (t j) * w.im := mul_pos (one_div_pos.mpr (hdpos _ hc)) (himpos _ (ht j))
    have he : ((-1 : ℝ)^n) * (y (t j) * w.im * realSquare n (y (t j)) -
        C * (-1 : ℝ)^j.val) = 0 := by
      simp only [Complex.mul_im, Complex.mul_re, Complex.sub_im, Complex.sub_re,
        Complex.conj_im, Complex.conj_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero, zero_mul,
        sub_zero,add_zero,zero_add,Complex.neg_re,Complex.neg_im,Complex.one_re,Complex.one_im] at himag
      rw [hpolarAt j] at himag
      dsimp [C,w]
      linear_combination -(1/2:ℝ) * himag
    have he' := (mul_eq_zero.mp he).resolve_left hs
    have hpw : (-1 : ℝ)^j.val * (-1 : ℝ)^j.val = 1 := by rw [← mul_pow]; simp
    have hm : (y (t j) * w.im) * ((-1 : ℝ)^j.val * realSquare n (y (t j))) = C := by
      calc
        _ = (-1 : ℝ)^j.val * (y (t j) * w.im * realSquare n (y (t j))) := by ring
        _ = (-1 : ℝ)^j.val * (C * (-1 : ℝ)^j.val) := by rw [sub_eq_zero.mp he']
        _ = C := by rw [← mul_left_comm C, hpw, mul_one]
    exact pos_of_mul_pos_right (hm ▸ hC) hp.le


private noncomputable def cosineParam (w : ℝ) := (1-w)/(2*Real.sqrt w)

private noncomputable def heightOfCosine (c : ℝ) := (Real.sqrt (1+c^2)-c)^2

private theorem heightOfCosine_pos (c : ℝ) : 0 < heightOfCosine c := by
  have ht := Real.sq_sqrt (show 0 ≤ 1+c^2 by positivity)
  have hp : 0 < Real.sqrt (1+c^2)-c := by nlinarith [Real.sqrt_nonneg (1+c^2)]
  exact sq_pos_of_pos hp

private theorem cosine_heightOfCosine (c : ℝ) : cosineParam (heightOfCosine c) = c := by
  have ht := Real.sq_sqrt (show 0 ≤ 1+c^2 by positivity)
  have hp : 0 < Real.sqrt (1+c^2)-c := by nlinarith [Real.sqrt_nonneg (1+c^2)]
  unfold cosineParam heightOfCosine
  rw [Real.sqrt_sq hp.le]
  apply (div_eq_iff (by positivity : 2*(Real.sqrt (1+c^2)-c) ≠ 0)).mpr
  nlinarith

private theorem cosineParam_strictAnti : StrictAntiOn cosineParam (Set.Ioi 0) := by
  intro u hu v hv huv
  have h₁ := Real.sqrt_pos.mpr hu
  have h₂ := Real.sqrt_pos.mpr hv
  have h₃ := Real.sqrt_lt_sqrt hu.le huv
  have h₄ := Real.sq_sqrt hu.le
  have h₅ := Real.sq_sqrt hv.le
  have form (w : ℝ) (hw : 0 < w) :
      cosineParam w = ((Real.sqrt w)⁻¹ - Real.sqrt w)/2 := by
    unfold cosineParam
    have h := Real.sqrt_pos.mpr hw
    field_simp
    nlinarith [Real.sq_sqrt hw.le]
  rw [form u hu, form v hv]
  have hr := inv_lt_inv₀ h₂ h₁ |>.mpr h₃
  linarith

private theorem squareRootThreshold_bounds :
    0 < Real.sqrt 2 - 1 ∧ Real.sqrt 2 - 1 < 1 ∧
      0 < cosineParam (Real.sqrt 2 - 1) ∧ cosineParam (Real.sqrt 2 - 1) < 1 := by
  have hsq := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hsn := Real.sqrt_nonneg 2
  have hr : (1/4:ℝ) < Real.sqrt 2-1 := by nlinarith
  have hr' : Real.sqrt 2-1 < 1 := by nlinarith
  have hs : (1/2:ℝ) < Real.sqrt (Real.sqrt 2-1) := by
    have h := Real.sqrt_lt_sqrt (show (0:ℝ) ≤ 1/4 by norm_num) hr
    rw [show Real.sqrt (1/4:ℝ) = 1/2 by
      rw [show (1/4:ℝ) = (1/2)^2 by norm_num, Real.sqrt_sq (by norm_num)]] at h
    exact h
  refine ⟨by linarith,hr',?_ ,?_⟩
  · unfold cosineParam
    exact div_pos (by linarith) (by linarith)
  · unfold cosineParam
    exact (div_lt_one (by linarith)).mpr (by linarith)

private theorem involution_interval {u : ℝ} (hu : 0 < u) (hur : u < Real.sqrt 2-1) :
    let v := (1-u)/(1+u)
    let y := 1/(u*v)
    Real.sqrt 2-1 < v ∧ v < 1 ∧ u < v ∧
      u+v+u*v = 1 ∧ 3+2*Real.sqrt 2 < y := by
  dsimp
  let r := Real.sqrt 2-1
  let v := (1-u)/(1+u)
  have hr := squareRootThreshold_bounds
  have hsu := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hrpos : 0 < r := hr.1
  have hrlt : r < 1 := hr.2.1
  have hrel : r+r+r*r = 1 := by dsimp [r]; nlinarith
  have hrelv : u+v+u*v = 1 := by
    dsimp [v]
    field_simp
    ring
  have hrv : r < v := by
    dsimp [v]
    apply (lt_div_iff₀ (by linarith : 0 < 1+u)).mpr
    have hh := mul_lt_mul_of_pos_left hur hrpos
    linarith
  have hv1 : v < 1 := by
    dsimp [v]
    exact (div_lt_one (by linarith)).mpr (by linarith)
  have huv : u < v := hur.trans hrv
  refine ⟨hrv,hv1,huv,hrelv,?_⟩
  have huvpos : 0 < u*v := mul_pos hu (hrpos.trans hrv)
  have hprod : u*v < r*r := by
    have he : r*r-u*v = (r-u)^2/(1+u) := by
      dsimp [v]
      field_simp
      nlinarith [hrel,congrArg (fun a : ℝ => u*a) hrel]
    have hd := div_pos (sq_pos_of_pos (sub_pos.mpr hur)) (show 0 < 1+u by linarith)
    linarith
  have hriv : 1/(r*r) = 3+2*Real.sqrt 2 := by
    apply (div_eq_iff (by positivity : r*r ≠ 0)).mpr
    dsimp [r]
    nlinarith [hsu, congrArg (fun x : ℝ => Real.sqrt 2*x) hsu]
  change 3+2*Real.sqrt 2 < 1/(u*v)
  rw [← hriv]
  exact one_div_lt_one_div_of_lt huvpos hprod


private noncomputable def realOrdinary (n : ℕ) (y : ℝ) :=
  (ordinaryRow n).eval₂ (Int.castRingHom ℝ) (-y)

private theorem ofReal_realOrdinary (n : ℕ) (y : ℝ) :
    (realOrdinary n y : ℂ) = (ordinaryRow n).eval₂ (Int.castRingHom ℂ) (-(y : ℂ)) := by
  simp [realOrdinary, ordinaryRow, Polynomial.eval₂_finsetSum]

private theorem outerReal_sign_at_extremum (n j : ℕ)
    (hscaled : ∀ w : ℝ, 0 < w → realOrdinary n w =
      Real.sqrt w ^ n * (Polynomial.Chebyshev.U ℝ n).eval (cosineParam w))
    (θ : ℝ) (hθ : 0 < θ ∧ θ < Real.pi/2)
    (hlevel : ((n:ℝ)+1)*θ = Real.pi/2 + j*Real.pi)
    {u : ℝ} (hu : 0 < u) (hur : u < Real.sqrt 2-1)
    (hcos : cosineParam u = Real.cos θ) :
    let v := (1-u)/(1+u)
    0 < (-1 : ℝ)^(n+j) * realSquare n (1/(u*v)) := by
  dsimp only
  let v := (1-u)/(1+u)
  let y := 1/(u*v)
  obtain ⟨hvr,hv1,huv,hrel,hybig⟩ := involution_interval hu hur
  change Real.sqrt 2-1 < v at hvr
  change v < 1 at hv1
  change u < v at huv
  change u+v+u*v = 1 at hrel
  have hv : 0 < v := hu.trans huv
  have hcp : 0 < cosineParam v := by
    unfold cosineParam
    positivity
  have hclt : cosineParam v < Real.cos θ := by
    rw [← hcos]
    exact cosineParam_strictAnti hu hv huv
  have hcc : cosineParam v < 1 := hclt.trans_le (Real.cos_le_one _)
  let ϕ := Real.arccos (cosineParam v)
  have hϕ : 0 < ϕ ∧ ϕ < Real.pi/2 :=
    ⟨Real.arccos_pos.mpr hcc, Real.arccos_lt_pi_div_two.mpr hcp⟩
  have hϕcos : Real.cos ϕ = cosineParam v := Real.cos_arccos (by linarith) hcc.le
  have hθϕ : θ < ϕ := by
    by_contra! hle
    have hleCos := Real.strictAntiOn_cos.antitoneOn
      ⟨hϕ.1.le, by linarith [hϕ.2,Real.pi_pos]⟩
      ⟨hθ.1.le, by linarith [hθ.2,Real.pi_pos]⟩ hle
    rw [hϕcos] at hleCos
    exact (not_le_of_gt hclt) hleCos
  have hsθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  have hsϕ : 0 < Real.sin ϕ := Real.sin_pos_of_pos_of_lt_pi hϕ.1 (by linarith [hϕ.2, Real.pi_pos])
  have hslt : Real.sin θ < Real.sin ϕ := Real.strictMonoOn_sin
    ⟨by linarith [hθ.1,Real.pi_pos],hθ.2.le⟩
    ⟨by linarith [hϕ.1,Real.pi_pos],hϕ.2.le⟩ hθϕ
  let den (w β : ℝ) := Real.sqrt w^(n+2) * Real.sin β
  have hdu : 0 < den u θ := mul_pos (pow_pos (Real.sqrt_pos.mpr hu) _) hsθ
  have hdv : 0 < den v ϕ := mul_pos (pow_pos (Real.sqrt_pos.mpr hv) _) hsϕ
  have hdlt : den u θ < den v ϕ := by
    have hsp := pow_lt_pow_left₀ (Real.sqrt_lt_sqrt hu.le huv)
      (Real.sqrt_nonneg u) (by omega : n+2 ≠ 0)
    exact mul_lt_mul hsp hslt.le hsθ (by positivity)
  let A (w : ℝ) := realOrdinary n w / w^(n+1)
  have hform (w β : ℝ) (hw : 0 < w) (hb : 0 < Real.sin β) (hbc : cosineParam w = Real.cos β) :
      A w = Real.sin (((n:ℝ)+1)*β) / den w β := by
    have hsq := Real.sq_sqrt hw.le
    have hs : Real.sqrt w ≠ 0 := (Real.sqrt_pos.mpr hw).ne'
    have hU := Polynomial.Chebyshev.U_real_cos β (n : ℤ)
    push_cast at hU
    unfold A den
    rw [hscaled w hw, hbc, ← hU]
    have hp : w^(n+1) = Real.sqrt w^n * Real.sqrt w^(n+2) := by
      calc
        _ = (Real.sqrt w^2)^(n+1) := by rw [hsq]
        _ = Real.sqrt w^(2*(n+1)) := by rw [pow_mul]
        _ = _ := by rw [show 2*(n+1) = n+(n+2) by omega,pow_add]
    rw [hp]
    field_simp
  have hu' := hform u θ hu hsθ hcos
  have hv' := hform v ϕ hv hsϕ hϕcos.symm
  rw [hlevel,Real.sin_add_nat_mul_pi,Real.sin_pi_div_two,mul_one] at hu'
  have hsgn : (-1 : ℝ)^j * (-1 : ℝ)^j = 1 := by rw [← mul_pow]; simp
  have hAval : |A v| < 1 / den u θ := by
    rw [hv',abs_div,abs_of_pos hdv]
    apply (div_le_div_of_nonneg_right (abs_le.mpr ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩)
      hdv.le).trans_lt
    exact one_div_lt_one_div_of_lt hdu hdlt
  have hApos : 0 < (-1 : ℝ)^j * (A u-A v) := by
    rw [mul_sub, hu',← mul_div_assoc,hsgn,sub_pos]
    calc
      _ ≤ |(-1 : ℝ)^j * A v| := le_abs_self _
      _ = |A v| := by simp [abs_mul]
      _ < _ := hAval
  have hy : y*u*v = 1 := by
    dsimp [y]
    rw [mul_assoc,one_div_mul_cancel (mul_ne_zero hu.ne' hv.ne')]
  have hdd := source_correspondence.2.2.2 (u : ℂ) (v : ℂ) (y : ℂ)
    (by exact_mod_cast hu.ne') (by exact_mod_cast hv.ne')
    (by exact_mod_cast hrel) (by exact_mod_cast hy) n
  rw [← ofReal_realSquare,← ofReal_realOrdinary,← ofReal_realOrdinary] at hdd
  have hre := congrArg Complex.re hdd
  simp only [← Complex.ofReal_neg,← Complex.ofReal_sub,← Complex.ofReal_mul,
    ← Complex.ofReal_div,← Complex.ofReal_pow,Complex.ofReal_re] at hre
  have hformG : y*(v-u)*(-1:ℝ)^n*realSquare n y = A u-A v := by
    exact_mod_cast hre
  change 0 < (-1 : ℝ)^(n+j) * realSquare n y
  rw [← hformG] at hApos
  have hh : 0 < y*(v-u) := mul_pos (one_div_pos.mpr (mul_pos hu hv)) (sub_pos.mpr huv)
  have he : y*(v-u)*((-1 : ℝ)^(n+j)*realSquare n y) =
      (-1 : ℝ)^j*(y*(v-u)*(-1:ℝ)^n*realSquare n y) := by rw [pow_add]; ring
  rw [← he] at hApos
  exact pos_of_mul_pos_right hApos hh.le


private theorem height_strictAnti : StrictAnti heightOfCosine := by
  intro x y h
  have hx := heightOfCosine_pos x
  have hy := heightOfCosine_pos y
  by_contra! hc
  rcases hc.eq_or_lt with he | hlt
  · rw [← cosine_heightOfCosine x,he,cosine_heightOfCosine] at h
    exact lt_irrefl _ h
  · have h' := cosineParam_strictAnti hx hy hlt
    rw [cosine_heightOfCosine,cosine_heightOfCosine] at h'
    exact (lt_asymm h h')

private theorem outerY_strictAnti :
    StrictAntiOn (fun u : ℝ => 1/(u*((1-u)/(1+u)))) (Set.Ioo 0 (Real.sqrt 2-1)) := by
  intro u hu w hw huw
  have hr := squareRootThreshold_bounds
  have hupos : 0 < u*((1-u)/(1+u)) := mul_pos hu.1 (by
    apply div_pos <;> linarith [hu.1,hu.2,hr.2.1])
  apply one_div_lt_one_div_of_lt hupos
  have heu : 0 < 1+u := by linarith [hu.1]
  have hew : 0 < 1+w := by linarith [hw.1]
  rw [← mul_div_assoc, ← mul_div_assoc, div_lt_div_iff₀ heu hew]
  have hu_r := hu.2
  have hw_r := hw.2
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have h1 : (1+u)*(1+w) < 2 := by
    have ha : 1+u < Real.sqrt 2 := by linarith
    have hb : 1+w < Real.sqrt 2 := by linarith
    nlinarith [mul_lt_mul ha hb.le hew (Real.sqrt_nonneg 2)]
  nlinarith [mul_pos (sub_pos.mpr huw) (sub_pos.mpr h1)]

private theorem outer_sign_samples (n : ℕ)
    (hscaled : ∀ w : ℝ, 0 < w → realOrdinary n w =
      Real.sqrt w^n * (Polynomial.Chebyshev.U ℝ n).eval (cosineParam w)) :
    let z : Fin n → ℝ := fun i =>
      heightOfCosine (Real.cos (((i.val:ℝ)+1)*Real.pi/(n+1)))
    let k := (univ.filter fun i => z i < Real.sqrt 2-1).card
    ∃ s : Fin k → ℝ, StrictAnti s ∧ (∀ i, 3+2*Real.sqrt 2 < s i) ∧
      ∀ i, 0 < (-1 : ℝ)^(n+i.val) * realSquare n (s i) := by
  classical
  let z : Fin n → ℝ := fun i => heightOfCosine (Real.cos (((i.val:ℝ)+1)*Real.pi/(n+1)))
  let k := (univ.filter fun i => z i < Real.sqrt 2-1).card
  let θ (i : ℕ) := ((i:ℝ)+1/2)*Real.pi/(n+1)
  let u (i : ℕ) := heightOfCosine (Real.cos (θ i))
  let y (i : Fin k) := 1/(u i.val*((1-u i.val)/(1+u i.val)))
  have hk : k ≤ n := by
    dsimp [k]
    simpa using (card_filter_le (s := (univ : Finset (Fin n))) (fun i => z i < Real.sqrt 2-1))
  have hangleBounds (i : Fin n) :
      ((i.val:ℝ)+1)*Real.pi/(n+1) ∈ Set.Ioo 0 Real.pi := by
    constructor
    · positivity
    · have hi : (i.val:ℝ)<n := by exact_mod_cast i.isLt
      apply (div_lt_iff₀ (by positivity : (0:ℝ)<n+1)).mpr
      exact (mul_lt_mul_of_pos_right (by linarith : (i.val:ℝ)+1 < n+1) Real.pi_pos).trans_le (by ring_nf; exact le_rfl)
  have hmonoZ : StrictMono z := by
    intro i j hij
    apply height_strictAnti
    apply Real.strictAntiOn_cos (Set.Ioo_subset_Icc_self (hangleBounds i)) (Set.Ioo_subset_Icc_self (hangleBounds j))
    have h : (i.val:ℝ) < j.val := by exact_mod_cast (show i.val < j.val from hij)
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by linarith) Real.pi_pos) (by positivity)
  have hz (i : Fin k) : z ⟨i.val,i.isLt.trans_le hk⟩ < Real.sqrt 2-1 := by
    let j : Fin n := ⟨i.val,i.isLt.trans_le hk⟩
    change z j < Real.sqrt 2-1
    by_contra! h
    have hs : (univ.filter fun i => z i < Real.sqrt 2-1) ⊆ Finset.Iio j := by
      intro p hp
      apply Finset.mem_Iio.mpr
      by_contra! hpj
      exact (not_lt_of_ge (h.trans (hmonoZ.monotone hpj))) (Finset.mem_filter.mp hp).2
    have hc := Finset.card_le_card hs
    rw [Fin.card_Iio] at hc
    change k ≤ i.val at hc
    omega
  have hθ0 (i : Fin k) : 0 < θ i.val := by dsimp [θ]; positivity
  have hθupper (i : Fin k) : θ i.val < ((i.val:ℝ)+1)*Real.pi/(n+1) := by
    dsimp [θ]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by linarith) Real.pi_pos) (by positivity)
  have hu_lt (i : Fin k) : u i.val < Real.sqrt 2-1 := by
    have hj := hangleBounds (⟨i.val,i.isLt.trans_le hk⟩ : Fin n)
    have h := Real.strictAntiOn_cos
      ⟨(hθ0 i).le, (hθupper i).le.trans hj.2.le⟩ (Set.Ioo_subset_Icc_self hj) (hθupper i)
    exact (height_strictAnti h).trans (hz i)
  have hθhalf (i : Fin k) : θ i.val < Real.pi/2 := by
    have h := cosineParam_strictAnti (heightOfCosine_pos _) squareRootThreshold_bounds.1 (hu_lt i)
    change cosineParam (Real.sqrt 2-1) < cosineParam (heightOfCosine (Real.cos (θ i.val))) at h
    rw [cosine_heightOfCosine] at h
    have hp := squareRootThreshold_bounds.2.2.1.trans h
    by_contra! hle
    have hleCos := Real.strictAntiOn_cos.antitoneOn
      (show Real.pi/2 ∈ Set.Icc 0 Real.pi from ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩)
      ⟨(hθ0 i).le, (hθupper i).le.trans (hangleBounds ⟨i.val,i.isLt.trans_le hk⟩).2.le⟩ hle
    rw [Real.cos_pi_div_two] at hleCos
    exact (not_le_of_gt hp) hleCos
  refine ⟨y, ?_, ?_, ?_⟩
  · intro i j hij
    apply outerY_strictAnti ⟨heightOfCosine_pos _,hu_lt i⟩
      ⟨heightOfCosine_pos _,hu_lt j⟩
    apply height_strictAnti
    apply Real.strictAntiOn_cos
      ⟨(hθ0 i).le,by linarith [hθhalf i,Real.pi_pos]⟩
      ⟨(hθ0 j).le,by linarith [hθhalf j,Real.pi_pos]⟩
    have h : (i.val:ℝ) < j.val := by exact_mod_cast (show i.val < j.val from hij)
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by linarith) Real.pi_pos) (by positivity)
  · intro i
    exact (involution_interval (heightOfCosine_pos _) (hu_lt i)).2.2.2.2
  · intro i
    apply outerReal_sign_at_extremum n i.val hscaled (θ i.val) ⟨hθ0 i,hθhalf i⟩
      ?_ (heightOfCosine_pos _) (hu_lt i) (cosine_heightOfCosine _)
    dsimp [θ]
    field_simp
    ring




private theorem append_alternating_samples (f : ℝ → ℝ) {N k : ℕ} (cut lower : ℝ)
    (a : Fin (N+1) → ℝ) (b : Fin k → ℝ)
    (ha : StrictMono a) (hb : StrictAnti b)
    (ha_bounds : ∀ i, lower < a i ∧ a i < cut) (hb_bounds : ∀ i, cut < b i)
    (hs₁ : ∀ i, 0 < (-1 : ℝ)^i.val * f (a i))
    (hs₂ : ∀ i, 0 < (-1 : ℝ)^(N+k+i.val) * f (b i)) :
    ∃ s : Fin (N+k+1) → ℝ, StrictMono s ∧
      (∀ i, lower < s i) ∧ ∀ i, 0 < (-1 : ℝ)^i.val * f (s i) := by
  have hcut : lower < cut := (ha_bounds 0).1.trans (ha_bounds 0).2
  let toRight (i : Fin (N+k+1)) (hi : ¬i.val < N+1) : Fin k :=
    ⟨k-1-(i.val-(N+1)), by omega⟩
  let s (i : Fin (N+k+1)) : ℝ :=
    if hi : i.val < N+1 then a ⟨i.val,hi⟩ else b (toRight i hi)
  refine ⟨s,?_,?_,?_⟩
  · intro i j hij
    have hij : i.val < j.val := hij
    by_cases hj : j.val < N+1
    · have hi : i.val < N+1 := by omega
      simp only [s,dite_eq_left hi,dite_eq_left hj]
      exact ha hij
    · by_cases hi : i.val < N+1
      · simp only [s,dite_eq_left hi,dite_eq_right hj]
        exact (ha_bounds _).2.trans (hb_bounds _)
      · simp only [s,dite_eq_right hi,dite_eq_right hj]
        apply hb
        change k-1-(j.val-(N+1)) < k-1-(i.val-(N+1))
        omega
  · intro i
    by_cases hi : i.val < N+1
    · simp only [s,dite_eq_left hi]
      exact (ha_bounds _).1
    · simp only [s,dite_eq_right hi]
      exact hcut.trans (hb_bounds _)
  · intro i
    by_cases hi : i.val < N+1
    · simp only [s,dite_eq_left hi]
      exact hs₁ ⟨i.val,hi⟩
    · simp only [s,dite_eq_right hi]
      let j := toRight i hi
      have hindex : N+k+j.val = i.val + 2*j.val := by dsimp [j,toRight]; omega
      have hsign := hs₂ j
      rw [hindex,pow_add,pow_mul] at hsign
      simpa using hsign

private theorem alternating_sign_product (f : ℝ → ℝ) {n : ℕ} (s : Fin (n+1) → ℝ)
    (hs : ∀ i, 0 < (-1 : ℝ)^i.val * f (s i)) (i : Fin n) :
    f (s i.castSucc)*f (s i.succ) < 0 := by
  have h := mul_pos (hs i.castSucc) (hs i.succ)
  have he : (-1 : ℝ)^i.castSucc.val * (-1 : ℝ)^i.succ.val = -1 := by
    change (-1 : ℝ)^i.val * (-1 : ℝ)^(i.val+1) = -1
    rw [pow_succ,← mul_assoc, ← mul_pow]
    norm_num
  have h' : 0 < ((-1 : ℝ)^i.castSucc.val * (-1 : ℝ)^i.succ.val) *
      (f (s i.castSucc)*f (s i.succ)) := by
    convert h using 1 <;> ring
  rw [he,neg_one_mul] at h'
  linarith



private theorem roots_exhaust_degree (p : Polynomial ℂ) {n : ℕ}
    (hp : p ≠ 0) (hd : p.natDegree ≤ n) (r : Fin n → ℝ) (hr : StrictMono r)
    (hneg : ∀ i, 0 < r i) (hroot : ∀ i, p.eval (-(r i : ℂ)) = 0)
    (w : ℂ) (hw : p.eval w = 0) : w.im = 0 ∧ w.re < 0 := by
  classical
  let s : Finset ℂ := univ.image (fun i : Fin n => -(r i : ℂ))
  have hinj : Function.Injective (fun i : Fin n => -(r i : ℂ)) := fun _ _ h =>
    hr.injective (Complex.ofReal_injective (neg_injective h))
  have hcard : s.card = n := by simp [s,card_image_of_injective _ hinj]
  have hs : s ⊆ p.roots.toFinset := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr (hroot i))
  have hc := (Multiset.toFinset_card_le p.roots).trans ((Polynomial.card_roots' p).trans hd)
  have he := Finset.eq_of_subset_of_card_le hs (hc.trans hcard.ge)
  have hm : w ∈ s := by
    rw [he]
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr hw)
  obtain ⟨i,_,rfl⟩ := mem_image.mp hm
  simpa using hneg i


private theorem squareRow_coeff (n k : ℕ) :
    (squareRow n).coeff k = if k ≤ n then (squareEntry n k : ℤ) else 0 := by
  classical
  simp [squareRow, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, sum_ite_eq,
    sum_ite_eq', Nat.lt_succ_iff, eq_comm]

private theorem squareRow_coeff_top (n : ℕ) : (squareRow n).coeff n = 1 := by
  rw [squareRow_coeff, ite_eq_left le_rfl]
  unfold squareEntry
  rw [Icc_self, sum_singleton, delannoy_as_binomials n n le_rfl]
  simp [delannoyPathCount]

private theorem realSquare_continuous (n : ℕ) : Continuous (realSquare n) := by
  change Continuous (fun y : ℝ => (squareRow n).eval₂ (Int.castRingHom ℝ) (-y))
  simp only [squareRow, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul,
    Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X]
  fun_prop

private theorem delannoy_all_roots (n : ℕ) :
    ∀ w : ℂ, (squareRow n).eval₂ (Int.castRingHom ℂ) w = 0 → w.im = 0 ∧ w.re < 0 := by
  classical

  have hrec : ∀ n : ℕ, ordinaryRow (n + 2) =
      (1 + Polynomial.X) * ordinaryRow (n + 1) + Polynomial.X * ordinaryRow n := by
    intro n
    have hd : ∀ (a b : Step) (s t : Finset (List Step)), a ≠ b →
        Disjoint (s.image (a :: ·)) (t.image (b :: ·)) := by
      intro a b s t hab
      apply disjoint_left.mpr
      intro p hp hq
      obtain ⟨u, _, rfl⟩ := mem_image.mp hp
      obtain ⟨v, _, hv⟩ := mem_image.mp hq
      exact hab (List.cons.inj hv).1.symm
    have hi : ∀ (a : Step) (s : Finset (List Step)),
        Set.InjOn (a :: ·) s := by
      intro a s u _ v _ huv
      exact (List.cons.inj huv).2
    unfold ordinaryRow
    rw [paths]
    simp only [show n + 1 ≠ 0 by omega, ite_false, Nat.add_sub_cancel]
    rw [sum_union (disjoint_union_left.mpr
      ⟨hd _ _ _ _ (by decide), hd _ _ _ _ (by decide)⟩),
      sum_union (hd _ _ _ _ (by decide))]
    rw [sum_image (hi _ _), sum_image (hi _ _), sum_image (hi _ _)]
    simp only [endpoint, pow_add, pow_one]
    simp_rw [mul_comm (Polynomial.X : Polynomial ℤ), ← sum_mul]
    ring
  have hzero : ordinaryRow 0 = 1 := by simp [ordinaryRow, paths, endpoint]
  have hone : ordinaryRow 1 = 1 + Polynomial.X := by
    simp [ordinaryRow, paths, endpoint, add_comm]
  have hdegree : ∀ m : ℕ, (ordinaryRow m).Monic ∧ (ordinaryRow m).degree = m := by
    intro m
    induction m using Nat.twoStepInduction with
    | zero => simp [hzero]
    | one => simpa [hone, add_comm] using
        And.intro (Polynomial.monic_X_add_C (1 : ℤ)) (Polynomial.degree_X_add_C (1 : ℤ))
    | more m h0 h1 =>
      rw [hrec]
      have hd1 : ((1 + Polynomial.X) * ordinaryRow (m + 1)).degree = ((m + 2 : ℕ) : WithBot ℕ) := by
        rw [Polynomial.degree_mul, h1.2]
        rw [show (1 + Polynomial.X : Polynomial ℤ) = Polynomial.X + Polynomial.C 1 by simp [add_comm],
          Polynomial.degree_X_add_C]
        norm_num [Nat.cast_add, add_comm, add_left_comm, add_assoc]
      have hd0 : (Polynomial.X * ordinaryRow m).degree = ((m + 1 : ℕ) : WithBot ℕ) := by
        rw [Polynomial.degree_mul, h0.2]
        simp [add_comm]
      have hlt : (Polynomial.X * ordinaryRow m).degree <
          ((1 + Polynomial.X) * ordinaryRow (m + 1)).degree := by
        rw [hd0, hd1]
        exact_mod_cast (show m + 1 < m + 2 by omega)
      have hm : (1 + Polynomial.X : Polynomial ℤ).Monic := by
        simpa [add_comm] using Polynomial.monic_X_add_C (1 : ℤ)
      exact ⟨(hm.mul h1.1).add_of_left hlt,
        (Polynomial.degree_add_eq_left_of_degree_lt hlt).trans hd1⟩
  have hscaled : ∀ (m : ℕ) (u : ℝ), 0 < u →
      (ordinaryRow m).eval₂ (Int.castRingHom ℝ) (-u) =
        Real.sqrt u ^ m * (Polynomial.Chebyshev.U ℝ m).eval
          ((1 - u) / (2 * Real.sqrt u)) := by
    intro m u hu
    have hs : Real.sqrt u ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hu)
    have hsq := Real.sq_sqrt hu.le
    induction m using Nat.twoStepInduction with
    | zero => simp [hzero, Polynomial.Chebyshev.U]
    | one =>
      simp [hone, Polynomial.Chebyshev.U]
      field_simp
      ring
    | more m h0 h1 =>
      rw [hrec]
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_one,
        Polynomial.eval₂_X, h0, h1]
      rw [show ((m + 2 : ℕ) : ℤ) = (m : ℤ) + 2 by omega,
        Polynomial.Chebyshev.U_add_two]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_X, Nat.cast_add, Nat.cast_one, pow_succ]
      field_simp
      linear_combination hsq * (Polynomial.Chebyshev.U ℝ m).eval ((1-u)/(Real.sqrt u*2))
  let c : Fin n → ℝ := fun i => Real.cos (((i : ℕ) + 1 : ℝ) * Real.pi / (n + 1))
  let s : Fin n → ℝ := fun i => Real.sqrt (1 + c i ^ 2) - c i
  let z : Fin n → ℝ := fun i => s i ^ 2
  have hs : ∀ i, 0 < s i := by
    intro i
    have ht := Real.sq_sqrt (show 0 ≤ 1 + c i ^ 2 by positivity)
    have ht0 := Real.sqrt_nonneg (1 + c i ^ 2)
    dsimp only [s]
    nlinarith [sq_nonneg (c i)]
  have hz : ∀ i, 0 < z i := fun i => sq_pos_of_pos (hs i)
  have hc : ∀ i, (1 - z i) / (2 * Real.sqrt (z i)) = c i := by
    intro i
    have ht := Real.sq_sqrt (show 0 ≤ 1 + c i ^ 2 by positivity)
    have hsqrt : Real.sqrt (z i) = s i := by
      dsimp only [z]
      exact Real.sqrt_sq (hs i).le
    rw [hsqrt]
    apply (div_eq_iff (ne_of_gt (mul_pos (by norm_num) (hs i)))).2
    dsimp only [z, s]
    nlinarith
  have hcinj : Function.Injective c := by
    intro i j hij
    have h := (Finset.range n).nodup_map_iff_injOn.mp
      (Polynomial.Chebyshev.roots_U_real_nodup n)
    apply Fin.ext
    exact h (by simp) (by simp) hij
  have hzinj : Function.Injective z := by
    intro i j hij
    apply hcinj
    rw [← hc i, ← hc j, hij]
  have hroot : ∀ i, (ordinaryRow n).eval₂ (Int.castRingHom ℝ) (-z i) = 0 := by
    intro i
    rw [hscaled n (z i) (hz i), hc i]
    have hr : c i ∈ (Polynomial.Chebyshev.U ℝ n).roots := by
      rw [Polynomial.Chebyshev.roots_U_real]
      exact Finset.mem_val.mpr (mem_image.mpr ⟨i, by simp, rfl⟩)
    rw [(Polynomial.mem_roots (Polynomial.Chebyshev.U_ne_zero ℝ n (by omega))).mp hr, mul_zero]
  have hthreshold : ∀ i, z i ≠ Real.sqrt 2 - 1 := by
    intro i hi
    have hr := hroot i
    rw [hi, neg_sub] at hr
    exact source_correspondence.2.2.1 n hr
  let T : Polynomial ℝ := (ordinaryRow n).map (Int.castRingHom ℝ)
  let S : Finset ℝ := univ.image fun i => -z i
  have hS : T.roots = S.val := by
    apply Polynomial.roots_eq_of_degree_eq_card
    · intro x hx
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      simpa only [T, Polynomial.eval_map] using hroot i
    · rw [card_image_of_injective _ (fun i j h => hzinj (neg_injective h)), card_univ,
        Fintype.card_fin]
      dsimp only [T]
      rw [Polynomial.degree_map_eq_of_injective (show Function.Injective (Int.castRingHom ℝ) from Int.cast_injective),
        (hdegree n).2]
  have hmonic : T.Monic := (hdegree n).1.map _
  have hfactor : T = ∏ i : Fin n, (Polynomial.X + Polynomial.C (z i)) := by
    have hcard : T.roots.card = T.natDegree := by
      rw [hS, Finset.card_val]
      dsimp only [S]
      rw [
        card_image_of_injective _ (fun i j h => hzinj (neg_injective h)), card_univ,
        Fintype.card_fin]
      exact (Polynomial.natDegree_eq_of_degree_eq_some (by
        dsimp only [T]
        rw [Polynomial.degree_map_eq_of_injective (show Function.Injective (Int.castRingHom ℝ) from Int.cast_injective),
          (hdegree n).2])).symm
    rw [← Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonic hcard, hS]
    rw [Finset.prod_map_val]
    dsimp only [S]
    rw [Finset.prod_image]
    · simp [sub_eq_add_neg]
    · intro i _ j _ hij
      exact hzinj (neg_injective hij)
  have hfacC : ∀ w : ℂ, (ordinaryRow n).eval₂ (Int.castRingHom ℂ) (-w) =
      (-1) ^ n * ∏ i, (w - (z i : ℂ)) := by
    intro w
    have hf := congrArg (fun p : Polynomial ℝ =>
      p.eval₂ (algebraMap ℝ ℂ) (-w)) hfactor
    simp only [T, Polynomial.eval₂_map, Polynomial.eval₂_finsetProd, Polynomial.eval₂_add,
      Polynomial.eval₂_X, Polynomial.eval₂_C] at hf
    rw [show (algebraMap ℝ ℂ).comp (Int.castRingHom ℝ) = Int.castRingHom ℂ from
      Subsingleton.elim _ _] at hf
    calc
      (ordinaryRow n).eval₂ (Int.castRingHom ℂ) (-w) =
          ∏ i : Fin n, (-w + (algebraMap ℝ ℂ) (z i)) := hf
      _ = ∏ i : Fin n, ((-1 : ℂ) * (w - (z i : ℂ))) := by
        apply prod_congr rfl
        intro i _
        change -w + (z i : ℂ) = -1 * (w - (z i : ℂ))
        ring
      _ = _ := by rw [prod_mul_distrib]; simp


  let N := (univ.filter fun i : Fin n => Real.sqrt 2 - 1 < z i).card
  let k := (univ.filter fun i : Fin n => z i < Real.sqrt 2 - 1).card
  have hN : N+k = n := by
    have hd : Disjoint (univ.filter fun i : Fin n => Real.sqrt 2-1 < z i)
        (univ.filter fun i : Fin n => z i < Real.sqrt 2-1) := by
      rw [Finset.disjoint_left]
      intro i hi hj
      exact (asymm (mem_filter.mp hi).2 (mem_filter.mp hj).2)
    have he : (univ.filter fun i : Fin n => Real.sqrt 2-1 < z i) ∪
        (univ.filter fun i : Fin n => z i < Real.sqrt 2-1) = univ := by
      ext i
      simpa using lt_or_gt_of_ne (hthreshold i).symm
    change (univ.filter fun i => Real.sqrt 2-1 < z i).card +
      (univ.filter fun i => z i < Real.sqrt 2-1).card = n
    rw [← card_union_of_disjoint hd,he,card_univ,Fintype.card_fin]
  obtain ⟨a,ha,habounds,haSigns⟩ := circle_sign_samples n z hz hthreshold hfacC
  have hscaled' (w : ℝ) (hw : 0 < w) :
      realOrdinary n w = Real.sqrt w^n *
        (Polynomial.Chebyshev.U ℝ n).eval (cosineParam w) := hscaled n w hw
  obtain ⟨b,hb,hbbounds,hbSigns⟩ := outer_sign_samples n hscaled'
  have hbs (i : Fin k) : 0 < (-1 : ℝ)^(N+k+i.val)*realSquare n (b i) := by
    rw [hN]
    exact hbSigns i
  have H := append_alternating_samples (realSquare n) (3+2*Real.sqrt 2)
    (3-2*Real.sqrt 2) a b ha hb habounds hbbounds haSigns hbs
  obtain ⟨samples,hmono,hpositive,hsgn⟩ := hN ▸ H
  obtain ⟨r,hr,hroots⟩ := disjoint_sign_intervals (realSquare n) (realSquare_continuous n)
    samples hmono (alternating_sign_product _ _ hsgn)
  intro w hw
  have hs2 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hpos : 0 < 3-2*Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  let P := (squareRow n).map (Int.castRingHom ℂ)
  have hp : P ≠ 0 := by
    intro h
    have hh := congrArg (fun p : Polynomial ℂ => p.coeff n) h
    simp only [P, Polynomial.coeff_map, squareRow_coeff_top, map_one, Polynomial.coeff_zero] at hh
    exact one_ne_zero hh
  have hd : P.natDegree ≤ n := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    simp [P, Polynomial.coeff_map,squareRow_coeff,not_le_of_gt hj]
  apply roots_exhaust_degree P hp hd r hr
  · intro i
    exact hpos.trans ((hpositive i.castSucc).trans (hroots i).1.1)
  · intro i
    simp only [P, Polynomial.eval_map, ← ofReal_realSquare, (hroots i).2,
      Complex.ofReal_zero]
  · simpa [P, Polynomial.eval_map] using hw

theorem wishpool_solution : wishpool_target_prop := by
  intro n w hw
  apply delannoy_all_roots n w
  rwa [squaredRow_agrees]
