import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Finset.Powerset
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

open Finset
namespace DyadicWordCount

private def weight (t k : ℕ) : ℕ :=
  (1000*t).choose k * 17^k * 183^(1000*t-k)

private theorem adjacent {t k : ℕ} (hk : k < 1000*t) :
    weight t (k+1) * ((k+1)*183) = weight t k * ((1000*t-k)*17) := by
  have hs : 1000*t-k = (1000*t-(k+1))+1 := by omega
  have he : 183^(1000*t-k) = (183:ℕ)^(1000*t-(k+1))*183 := by
    rw [hs, pow_succ]
  dsimp only [weight]
  rw [he, pow_succ 17]
  calc
    _ = ((1000*t).choose (k+1)*(k+1)) * (17^k*17*183^(1000*t-(k+1))*183) := by ring
    _ = _ := by rw [Nat.choose_succ_right_eq]; ring

private theorem peak (t k : ℕ) (hk : k ≤ 1000*t) : weight t k ≤ weight t (85*t) := by
  have up (a : ℕ) (ha : a < 85*t) : weight t a ≤ weight t (a+1) := by
    apply (mul_le_mul_iff_of_pos_right (by positivity : 0 < (a+1)*183)).mp
    rw [adjacent (by omega : a < 1000*t)]
    exact Nat.mul_le_mul_left _ (by omega)
  have down (a : ℕ) (ha : 85*t ≤ a) (hB : a < 1000*t) : weight t (a+1) ≤ weight t a := by
    apply (mul_le_mul_iff_of_pos_right (by positivity : 0 < (a+1)*183)).mp
    rw [adjacent hB]
    exact Nat.mul_le_mul_left _ (by omega)
  by_cases h : k ≤ 85*t
  · have climb (d : ℕ) (hd : k+d ≤ 85*t) : weight t k ≤ weight t (k+d) := by
      induction d with
      | zero => simp
      | succ d ih => exact (ih (by omega)).trans (up (k+d) (by omega))
    simpa [Nat.add_sub_of_le h] using climb (85*t-k) (by omega)
  · have descend (d : ℕ) (hd : 85*t+d ≤ 1000*t) : weight t (85*t+d) ≤ weight t (85*t) := by
      induction d with
      | zero => simp
      | succ d ih => exact (down (85*t+d) (by omega) (by omega)).trans (ih (by omega))
    simpa [Nat.add_sub_of_le (by omega : 85*t ≤ k)] using descend (k-85*t) (by omega)

private theorem mode_bound (t : ℕ) :
    200^(1000*t) ≤ (1000*t+1)*weight t (85*t) := by
  calc
    (200:ℕ)^(1000*t) = (17+183:ℕ)^(1000*t) := rfl
    _ = ∑ k ∈ range (1000*t+1), weight t k := by
      rw [add_pow]
      apply sum_congr rfl
      intro k hk
      simp only [weight, Nat.cast_id]
      ring
    _ ≤ ∑ _k ∈ range (1000*t+1), weight t (85*t) :=
      sum_le_sum fun k hk => peak t k (by simpa using Nat.le_of_lt_succ (mem_range.mp hk))
    _ = _ := by simp

/-- There are at least 2^(419t)/(1000t+1) ways to place exactly 85t transitions. -/
theorem fixed_transition_entropy (t : ℕ) :
    2^(419*t) ≤ (1000*t+1) * (1000*t).choose (85*t) := by
  have cert : (2:ℕ)^419*17^85*183^915 ≤ 200^1000 := by decide +kernel
  have raised := Nat.pow_le_pow_left cert t
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul] at raised
  have hb := mode_bound t
  unfold weight at hb
  have hsub : 1000*t - 85*t = 915*t := by omega
  rw [hsub] at hb
  apply (mul_le_mul_iff_of_pos_right (by positivity : 0 < (17:ℕ)^(85*t)*183^(915*t))).mp
  calc
    _ = 2^(419*t)*17^(85*t)*183^(915*t) := by ring
    _ ≤ _ := raised.trans hb
    _ = _ := by ring

end DyadicWordCount
open Finset
namespace DyadicWordCount

/-- Exact multiplicity of any fixed local transition pattern under fixed total weight. -/
theorem pattern_count {α : Type*} [DecidableEq α] (U W S : Finset α) (r : ℕ)
    (hWU : W ⊆ U) (hSW : S ⊆ W) (hr : S.card ≤ r) :
    ((U.powersetCard r).filter (fun A => A ∩ W = S)).card =
      (U.card-W.card).choose (r-S.card) := by
  have hsu : S ⊆ U \ (W \ S) := fun a ha =>
    mem_sdiff.mpr ⟨hWU (hSW ha), fun e => (mem_sdiff.mp e).2 ha⟩
  have eq : (U.powersetCard r).filter (fun A => A ∩ W = S) =
      ((U \ (W \ S)).powersetCard r).filter (S ⊆ ·) := by
    ext A
    simp only [mem_filter, mem_powersetCard]
    constructor
    · rintro ⟨⟨hu, hc⟩, hi⟩
      refine ⟨⟨fun x hx => mem_sdiff.mpr ⟨hu hx, ?_⟩, hc⟩, ?_⟩
      · intro e
        exact (mem_sdiff.mp e).2 (hi ▸ mem_inter.mpr ⟨hx,(mem_sdiff.mp e).1⟩)
      · intro x hx
        exact (mem_inter.mp (hi.symm ▸ hx)).1
    · rintro ⟨⟨hu,hc⟩,hs⟩
      refine ⟨⟨hu.trans sdiff_subset,hc⟩,?_⟩
      ext x
      constructor
      · intro hx
        obtain ⟨ha,hw⟩ := mem_inter.mp hx
        by_contra e
        exact (mem_sdiff.mp (hu ha)).2 (mem_sdiff.mpr ⟨hw,e⟩)
      · intro hx
        exact mem_inter.mpr ⟨hs hx,hSW hx⟩
  rw [eq, card_filter_powersetCard_subset _ _ _ hsu hr,
      card_sdiff_of_subset (sdiff_subset.trans hWU), card_sdiff_of_subset hSW]
  have := card_le_card hWU
  have := card_le_card hSW
  congr 1
  omega

/-- Extract a positive proportion of high words using only the mean and an upper bound. -/
theorem many_high_words {ι : Type*} (A : Finset ι) (Y : ι → ℝ) {N : ℝ}
    (hN : 0 < N) (hu : ∀ i ∈ A, Y i ≤ N)
    (hm : (745/1000 : ℝ)*N*A.card < ∑ i ∈ A, Y i) :
    (A.card : ℝ)/1000 < (A.filter fun i => (7442/10000:ℝ)*N < Y i).card := by
  classical
  let G := A.filter fun i => (7442/10000:ℝ)*N < Y i
  have hG : G ⊆ A := filter_subset _ _
  have bound : ∑ i ∈ A, Y i ≤ (A.card-G.card : ℝ)*((7442/10000:ℝ)*N) + G.card*N := by
    rw [← sum_sdiff hG]
    have bad := sum_le_sum (s := A \ G) (g := fun _ => (7442/10000:ℝ)*N)
      (f := Y) (by
        intro i hi
        obtain ⟨ha,hb⟩ := mem_sdiff.mp hi
        exact le_of_not_gt fun h => hb (mem_filter.mpr ⟨ha,h⟩))
    have good := sum_le_sum (s := G) (g := fun _ => N) (f := Y) (fun i hi => hu i (hG hi))
    convert add_le_add bad good using 1
    simp [card_sdiff_of_subset hG, Nat.cast_sub (card_le_card hG)]
  have hA : 0 ≤ (A.card : ℝ) := Nat.cast_nonneg _
  change (A.card : ℝ)/1000 < (G.card : ℝ)
  apply (mul_lt_mul_iff_left₀ hN).mp
  nlinarith [mul_nonneg hN.le hA]

noncomputable def truncated (L : ℕ) (x : ℝ) : ℂ :=
  ∑ j ∈ range L, Complex.exp (((2*Real.pi*↑⌊(65536:ℝ)*2^j*x⌋ / 65536 : ℝ) : ℂ)*Complex.I)

/-- At a level-N dyadic grid point every term added beyond N equals one. -/
theorem pad_truncated (N s k : ℕ) :
    truncated (N+s) ((k:ℝ)/2^N) = truncated N ((k:ℝ)/2^N) + (s:ℂ) := by
  unfold truncated
  rw [sum_range_add]
  congr 1
  calc
    _ = ∑ _j ∈ range s, (1:ℂ) := by
      apply sum_congr rfl
      intro j _
      have arg : (65536:ℝ)*2^(N+j)*((k:ℝ)/2^N) = (↑(65536 * 2^j * k : ℕ):ℝ) := by
        push_cast
        rw [pow_add]
        field_simp
      rw [arg, Int.floor_natCast]
      push_cast
      convert Complex.exp_nat_mul_two_pi_mul_I (2^j*k) using 2
      push_cast
      ring
    _ = _ := by simp

end DyadicWordCount
namespace DyadicWordCount

set_option maxRecDepth 4096 in
private theorem absorb (t : ℕ) (ht : 2000 ≤ t) :
    2^418 * (500 * (1000*t+1)) ≤ 2^t := by
  induction t, ht using Nat.le_induction with
  | base => decide +kernel
  | succ t ht ih =>
    rw [pow_succ (2:ℕ) t]
    have ht' : (500:ℕ)*(1000*(t+1)+1) ≤ 500*(1000*t+1)*2 := by omega
    exact (Nat.mul_le_mul_left ((2:ℕ)^(418:ℕ)) ht').trans (by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right 2 ih)

private theorem density_exponent (L t : ℕ) (ht : 2000 ≤ t) (hL : L ≤ 1000*t+1000) :
    (2:ℝ)^((209/500:ℝ)*L) * (500*(1000*(t:ℝ)+1)) ≤ (2:ℝ)^(419*t) := by
  have le : (209/500:ℝ)*L ≤ ((418*t+418:ℕ):ℝ) := by
    have h := Nat.cast_le (α := ℝ).mpr hL
    push_cast at h ⊢
    linarith
  have rpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) le
  rw [Real.rpow_natCast] at rpow
  have a : (2:ℝ)^418 * (500*(1000*(t:ℝ)+1)) ≤ (2:ℝ)^t := by
    exact_mod_cast absorb t ht
  calc
    _ ≤ (2:ℝ)^(418*t+418) * (500*(1000*(t:ℝ)+1)) :=
      mul_le_mul_of_nonneg_right rpow (by positivity)
    _ = (2:ℝ)^(418*t) * ((2:ℝ)^418 * (500*(1000*(t:ℝ)+1))) := by
      rw [pow_add, mul_assoc]
    _ ≤ (2:ℝ)^(418*t) * 2^t := mul_le_mul_of_nonneg_left a (by positivity)
    _ = _ := by rw [← pow_add]; congr 1; omega

/-- It is enough to bound the mean real part in a family of the fixed-transition size.
The conclusion is the exact research-desk word-count statement, with an explicit starting length. -/
theorem high_set_from_word_mean
    (hmean : ∀ t : ℕ, 2000 ≤ t → let N := 1000*t+1
      ∃ A ⊆ range (2^N), 2*(1000*t).choose (85*t) ≤ A.card ∧
        (745/1000:ℝ)*N*A.card <
          ∑ k ∈ A, (truncated N ((k:ℝ)/2^N)).re)
    (L : ℕ) (hL : 2000001 ≤ L) :
    ∃ S ⊆ range (2^L),
      (2:ℝ)^(-((291/500:ℝ)*L)) ≤ (S.card:ℝ)/(2:ℝ)^L ∧
        ∀ k ∈ S, (93/125:ℝ)*L + (2*Real.pi/65536)*L + 2*Real.pi <
          ‖truncated L ((k:ℝ)/2^L)‖ := by
  classical
  let t := (L-1)/1000
  let N := 1000*t+1
  let s := L-N
  have ht : 2000 ≤ t := by dsimp [t]; omega
  have hn : N ≤ L := by dsimp [N,t]; omega
  have hns : N+s = L := by dsimp [s]; omega
  have hceiling : L ≤ 1000*t + 1000 := by dsimp [t]; omega
  obtain ⟨A,hA,hcard,hm⟩ := hmean t ht
  let Y (k : ℕ) := (truncated N ((k:ℝ)/2^N)).re
  let G := A.filter fun i => (7442/10000:ℝ)*N < Y i
  have hpos : 0 < (N:ℝ) := by dsimp [N]; positivity
  have upper (k : ℕ) (_hk : k ∈ A) : Y k ≤ (N:ℝ) := by
    apply (Complex.re_le_norm _).trans
    unfold truncated
    refine (norm_sum_le _ _).trans ?_
    simp [Complex.norm_exp]
  have high : (A.card:ℝ)/1000 < (G.card:ℝ) := many_high_words A Y hpos upper hm
  have ent : (2:ℝ)^(419*t) ≤ (1000*(t:ℝ)+1)*((1000*t).choose (85*t):ℝ) := by
    exact_mod_cast fixed_transition_entropy t
  have bound : (2:ℝ)^((209/500:ℝ)*L) ≤ (G.card:ℝ) := by
    have hc := Nat.cast_le (α := ℝ).mpr hcard
    push_cast at hc
    have a : ((1000*t).choose (85*t):ℝ) ≤ 500*(G.card:ℝ) := by linarith
    have hb := (density_exponent L t ht hceiling).trans (ent.trans
      (mul_le_mul_of_nonneg_left a (by positivity)))
    apply (mul_le_mul_iff_of_pos_right (by positivity : 0 < 500*(1000*(t:ℝ)+1))).mp
    linarith only [hb]
  let S := G.image fun k => k*2^s
  refine ⟨S,?_,?_,?_⟩
  · intro k hk
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hk
    have ha' := mem_range.mp (hA (mem_filter.mp ha).1)
    rw [mem_range, ←hns, pow_add]
    exact (Nat.mul_lt_mul_right (by positivity)).mpr ha'
  · have hinj : Function.Injective (fun k : ℕ => k*2^s) :=
      fun i j h => Nat.eq_of_mul_eq_mul_right (by positivity) h
    rw [show S.card = G.card from card_image_of_injective _ hinj]
    apply (le_div_iff₀ (by positivity)).mpr
    rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0:ℝ)<2)]
    convert bound using 2; ring
  · intro k hk
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hk
    have height := (mem_filter.mp ha).2
    change _ < (truncated N ((a:ℝ)/2^N)).re at height
    have grid : (↑(a*2^s:ℕ):ℝ)/2^L = (a:ℝ)/2^N := by
      push_cast
      rw [←hns, pow_add]
      field_simp
    rw [grid, ←hns, pad_truncated]
    apply lt_of_lt_of_le _ (Complex.re_le_norm _)
    simp only [Complex.add_re, Complex.natCast_re, Nat.cast_add]
    have hπ := Real.pi_lt_d4
    have hb : (2000001:ℝ) ≤ (N:ℝ) := by
      exact_mod_cast (show 2000001 ≤ N by dsimp [N]; omega)
    have hn' := mul_le_mul_of_nonneg_right hπ.le hpos.le
    have hs' := mul_le_mul_of_nonneg_right hπ.le (Nat.cast_nonneg (α := ℝ) s)
    nlinarith only [height, hπ, hn', hs', hb, Nat.cast_nonneg (α := ℝ) s]

end DyadicWordCount
