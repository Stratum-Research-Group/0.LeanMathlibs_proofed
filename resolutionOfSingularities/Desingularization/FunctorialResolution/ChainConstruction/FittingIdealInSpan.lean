import Desingularization.FunctorialResolution.ChainConstruction.ReesChartData.ReesChartGenerators
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.TorusGradedCharts
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.ChainConstruction

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.JetTubes Desingularization.FunctorialResolution Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts

noncomputable section

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

private lemma generator_val' (Q : BigradedData A K) {ν : ℕ × ℕ} {x : K} (hx : x ∈ Q.piece ν) :
    ((Q.generator hx : Q.bigradedAlgebra) : AddMonoidAlgebra K (ℕ × ℕ)) = AddMonoidAlgebra.single ν x := rfl

private lemma algebraMap_val' (Q : BigradedData A K) (a : A) :
    ((algebraMap A Q.bigradedAlgebra a : Q.bigradedAlgebra) : AddMonoidAlgebra K (ℕ × ℕ)) =
      AddMonoidAlgebra.single 0 (algebraMap A K a) := rfl

private lemma isIntegralOverIdeal_algebraMap' {I : Ideal A} {c : A} (hc : c ∈ I) :
    IsIntegralOverIdeal (K := K) I (algebraMap A K c) := by
  refine ⟨0, fun i => if i = 1 then -c else 0, ?_, ?_⟩
  · intro i
    dsimp only
    split_ifs with h
    · subst h; simpa using I.neg_mem hc
    · exact zero_mem _
  · simp

private lemma mem_piece_of_mem' {Q : BigradedData A K} {𝔠 IS : Ideal A} (hR : IsReesData Q 𝔠 IS) {x : A}
    (hx : x ∈ 𝔠) : algebraMap A K x ∈ Q.piece (0 + 1, 0) := by
  have h : algebraMap A K x ∈ (Q.piece (0 + 1, 0) : Set K) := by
    rw [hR.2 (0 + 1, 0)]
    apply isIntegralOverIdeal_algebraMap'
    simpa using hx
  exact h

lemma elem_mem_map_of_mem_mul {Q : BigradedData A K} {𝔠 IS : Ideal A} (hR : IsReesData Q 𝔠 IS) {x : A} (hx : x ∈ 𝔠 * IS)
    (h : algebraMap A K x ∈ Q.piece (0 + 1, 0)) : Q.generator h ∈ IS.map (algebraMap A Q.bigradedAlgebra) := by
  have key : ∀ y ∈ 𝔠 * IS, ∃ hy : algebraMap A K y ∈ Q.piece (0 + 1, 0),
      Q.generator hy ∈ IS.map (algebraMap A Q.bigradedAlgebra) := by
    intro y hy
    refine Submodule.mul_induction_on hy ?_ ?_
    · intro a ha b hb
      have ha' := mem_piece_of_mem' hR ha
      refine ⟨mem_piece_of_mem' hR (𝔠.mul_mem_right b ha), ?_⟩
      have e : Q.generator (mem_piece_of_mem' hR (𝔠.mul_mem_right b ha)) =
          Q.generator ha' * algebraMap A Q.bigradedAlgebra b := by
        apply Subtype.ext
        rw [MulMemClass.coe_mul, generator_val', generator_val', algebraMap_val',
          AddMonoidAlgebra.single_mul_single, add_zero, map_mul]
      rw [e]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hb)
    · rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
      have hab : algebraMap A K (a + b) ∈ Q.piece (0 + 1, 0) := by
        rw [map_add]; exact add_mem ha hb
      refine ⟨hab, ?_⟩
      have e : Q.generator hab = Q.generator ha + Q.generator hb := by
        apply Subtype.ext
        rw [AddMemClass.coe_add, generator_val', generator_val', generator_val', map_add,
          AddMonoidAlgebra.single_add]
      rw [e]
      exact add_mem ha' hb'
  obtain ⟨_, hmem⟩ := key x hx
  exact hmem

lemma chartParameter_mem_map {Q : BigradedData A K} {𝔠 IS : Ideal A} (hR : IsReesData Q 𝔠 IS) {c c' : A}
    (hc : algebraMap A K c ∈ Q.piece (0 + 1, 0)) (hc' : algebraMap A K c' ∈ Q.piece (0, 0 + 1)) (hc'm : c' ∈ 𝔠 * IS) :
    Q.chartParameter hc hc' ∈ IS.map (algebraMap A (Q.Chart hc hc')) := by
  have h1 := elem_mem_map_of_mem_mul hR hc'm (Q.piece_step 0 0 hc')
  have hmap : IS.map (algebraMap A (Q.Chart hc hc')) =
      (IS.map (algebraMap A Q.bigradedAlgebra)).map (algebraMap Q.bigradedAlgebra (Q.Chart hc hc')) := by
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  unfold BigradedData.chartParameter
  rw [hmap, map_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ h1))

lemma weightedFittingIdeal_le_span_chartParameter (k : Type u) [Field k] [Algebra k A] (Q : BigradedData A K) {c c' : A}
    (hc : algebraMap A K c ∈ Q.piece (0 + 1, 0)) (hc' : algebraMap A K c' ∈ Q.piece (0, 0 + 1)) (s : Finset ℕ) (e : ℕ → K) :
    weightedFittingIdeal k Q hc hc' s e ≤ Ideal.span {Q.chartParameter hc hc'} := by
  unfold weightedFittingIdeal
  refine Finset.sum_induction _ (fun I => I ≤ Ideal.span {Q.chartParameter hc hc'}) ?_ (by simp) ?_
  · intro I J hI hJ
    rw [Submodule.add_eq_sup]
    exact sup_le hI hJ
  · intro D _
    exact Ideal.mul_le_right.trans Ideal.mul_le_left

lemma chartMap_algebraMap {Q : BigradedData A K} {𝔠 IS : Ideal A} (hR : IsReesData Q 𝔠 IS) {c c' : A}
    {hc : algebraMap A K c ∈ Q.piece (0 + 1, 0)} {hc' : algebraMap A K c' ∈ Q.piece (0, 0 + 1)}
    {ρ : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) (𝔠 * (𝔠 * IS)) (c * c') →+* Q.Chart hc hc'} (hX : IsInvariantChartEmbedding Q 𝔠 IS c c' hc hc' ρ) (a : A) :
    ρ (algebraMap A _ a) = algebraMap A (Q.Chart hc hc') a := by
  have hx : algebraMap A K a ∈ Q.piece (0, 0) := by
    have h := (Q.piece 0).smul_mem a Q.one_mem_piece
    rw [Algebra.smul_def, mul_one] at h
    exact h
  have h := hX.2.1 0 (algebraMap A K a) hx (algebraMap A _ a) (by
    rw [pow_zero, mul_one]
    exact IsScalarTower.algebraMap_apply A K _ a)
  rw [h, pow_zero, mul_one]
  have e : Q.generator hx = algebraMap A Q.bigradedAlgebra a := Subtype.ext rfl
  rw [e, ← IsScalarTower.algebraMap_apply]

private lemma coeff_mem_piece' (Q : BigradedData A K) {f : AddMonoidAlgebra K (ℕ × ℕ)}
    (hf : f ∈ Q.bigradedAlgebra) (ν : ℕ × ℕ) : f.coeff ν ∈ Q.piece ν := by
  classical
  unfold BigradedData.bigradedAlgebra at hf
  induction hf using Algebra.adjoin_induction generalizing ν with
  | mem x hx =>
    obtain ⟨ν', y, hy, rfl⟩ := hx
    unfold bigradedMonomial
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h
    · exact h ▸ hy
    · exact zero_mem _
  | algebraMap r =>
    rw [AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    split_ifs with h
    · subst h
      rw [Algebra.algebraMap_eq_smul_one]
      exact (Q.piece 0).smul_mem r Q.one_mem_piece
    · exact zero_mem _
  | add x y _ _ hx hy =>
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact add_mem (hx ν) (hy ν)
  | mul x y _ _ hx hy =>
    rw [AddMonoidAlgebra.coeff_mul]
    refine Submodule.finsuppSum_mem _ _ _ _ (fun a _ => ?_)
    refine Submodule.finsuppSum_mem _ _ _ _ (fun a' _ => ?_)
    split_ifs with h
    · exact h ▸ Q.mul_mem_piece _ _ _ _ (hx a) (hy a')
    · exact zero_mem _

private lemma mul_mem_smul_piece' (Q : BigradedData A K) (IS : Ideal A) {ν ν' : ℕ × ℕ} {p q : K}
    (hp : p ∈ Q.piece ν) (hq : q ∈ IS • Q.piece ν') : p * q ∈ IS • Q.piece (ν + ν') := by
  refine Submodule.smul_induction_on hq ?_ ?_
  · intro s hs q' hq'
    rw [mul_smul_comm]
    exact Submodule.smul_mem_smul hs (Q.mul_mem_piece _ _ _ _ hp hq')
  · intro a b ha hb
    rw [mul_add]
    exact add_mem ha hb

private lemma coeff_mem_smul_piece' (Q : BigradedData A K) (IS : Ideal A) {b : Q.bigradedAlgebra}
    (hb : b ∈ IS.map (algebraMap A Q.bigradedAlgebra)) (ν : ℕ × ℕ) :
    (b : AddMonoidAlgebra K (ℕ × ℕ)).coeff ν ∈ IS • Q.piece ν := by
  classical
  induction hb using Submodule.span_induction generalizing ν with
  | mem x hx =>
    obtain ⟨s, hs, rfl⟩ := hx
    rw [algebraMap_val', AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h
    · subst h
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem_smul hs Q.one_mem_piece
    · exact zero_mem _
  | zero => simp
  | add x y _ _ hx hy =>
    rw [AddMemClass.coe_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact add_mem (hx ν) (hy ν)
  | smul r x _ hx =>
    rw [smul_eq_mul, MulMemClass.coe_mul, AddMonoidAlgebra.coeff_mul]
    refine Submodule.finsuppSum_mem _ _ _ _ (fun a _ => ?_)
    refine Submodule.finsuppSum_mem _ _ _ _ (fun a' _ => ?_)
    split_ifs with h
    · exact h ▸ mul_mem_smul_piece' Q IS (coeff_mem_piece' Q r.2 a) (hx a')
    · exact zero_mem _

private lemma exists_chartMap_eq' {Q : BigradedData A K} {𝔠 IS : Ideal A} (hR : IsReesData Q 𝔠 IS) {c c' : A}
    {hc : algebraMap A K c ∈ Q.piece (0 + 1, 0)} {hc' : algebraMap A K c' ∈ Q.piece (0, 0 + 1)}
    {ρ : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) (𝔠 * (𝔠 * IS)) (c * c') →+* Q.Chart hc hc'} (hX : IsInvariantChartEmbedding Q 𝔠 IS c c' hc hc' ρ) (k : ℕ) {p : K}
    (hp : p ∈ IS • Q.piece (k, k)) :
    ∃ hp' : p ∈ Q.piece (k, k), ∃ w ∈ IS.map (algebraMap A (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) (𝔠 * (𝔠 * IS)) (c * c'))),
      ρ w = algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hp') *
        IsLocalization.Away.invSelf (Q.generator hc * Q.generator hc') ^ k := by
  refine Submodule.smul_induction_on hp ?_ ?_
  · intro s hs q hq
    have hq1 : s • q ∈ Q.piece (k, k) := (Q.piece (k, k)).smul_mem s hq
    obtain ⟨n, hn⟩ := (hX.2.2 (algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hq) *
      IsLocalization.Away.invSelf (Q.generator hc * Q.generator hc') ^ k)).1 ⟨k, q, hq, rfl⟩
    refine ⟨hq1, algebraMap A _ s * n, Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hs), ?_⟩
    have e : Q.generator hq1 = algebraMap A Q.bigradedAlgebra s * Q.generator hq := by
      apply Subtype.ext
      rw [MulMemClass.coe_mul, generator_val', generator_val', algebraMap_val',
        AddMonoidAlgebra.single_mul_single, zero_add, Algebra.smul_def]
    rw [map_mul, hn, chartMap_algebraMap hR hX s, e, map_mul, ← IsScalarTower.algebraMap_apply, mul_assoc]
  · rintro p q ⟨hp, w, hw, hρw⟩ ⟨hq, w', hw', hρw'⟩
    refine ⟨add_mem hp hq, w + w', add_mem hw hw', ?_⟩
    have e : Q.generator (add_mem hp hq) = Q.generator hp + Q.generator hq := by
      apply Subtype.ext
      rw [AddMemClass.coe_add, generator_val', generator_val', generator_val',
        AddMonoidAlgebra.single_add]
    rw [map_add, hρw, hρw', e, map_add, add_mul]

private lemma gen_pow_val' (Q : BigradedData A K) {c c' : A} (hc : algebraMap A K c ∈ Q.piece (0 + 1, 0))
    (hc' : algebraMap A K c' ∈ Q.piece (0, 0 + 1)) (n : ℕ) :
    (((Q.generator hc * Q.generator hc') ^ n : Q.bigradedAlgebra) : AddMonoidAlgebra K (ℕ × ℕ)) =
      AddMonoidAlgebra.single (n, n) ((algebraMap A K c * algebraMap A K c') ^ n) := by
  rw [SubmonoidClass.coe_pow, MulMemClass.coe_mul, generator_val', generator_val',
    AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_pow]
  congr 1
  ext <;> simp

lemma mem_map_of_chartMap_mem_map {Q : BigradedData A K} {𝔠 IS : Ideal A} (hR : IsReesData Q 𝔠 IS) {c c' : A}
    {hc : algebraMap A K c ∈ Q.piece (0 + 1, 0)} {hc' : algebraMap A K c' ∈ Q.piece (0, 0 + 1)}
    {ρ : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) (𝔠 * (𝔠 * IS)) (c * c') →+* Q.Chart hc hc'} (hX : IsInvariantChartEmbedding Q 𝔠 IS c c' hc hc' ρ)
    (y : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) (𝔠 * (𝔠 * IS)) (c * c')) (hy : ρ y ∈ IS.map (algebraMap A (Q.Chart hc hc'))) :
    y ∈ IS.map (algebraMap A (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) (𝔠 * (𝔠 * IS)) (c * c'))) := by
  classical
  have hmap : IS.map (algebraMap A (Q.Chart hc hc')) =
      (IS.map (algebraMap A Q.bigradedAlgebra)).map (algebraMap Q.bigradedAlgebra (Q.Chart hc hc')) := by
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  rw [hmap] at hy
  obtain ⟨⟨⟨b, hb⟩, ⟨m, hm⟩⟩, hbm⟩ := (IsLocalization.mem_map_algebraMap_iff
    (Submonoid.powers (Q.generator hc * Q.generator hc')) (Q.Chart hc hc')).1 hy
  obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff _ _).1 hm
  obtain ⟨j, x, hx, hρy⟩ := (hX.2.2 (ρ y)).2 ⟨y, rfl⟩
  have hGI : (algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hc * Q.generator hc')) * (IsLocalization.Away.invSelf (S := Q.Chart hc hc') (Q.generator hc * Q.generator hc')) = 1 := IsLocalization.Away.mul_invSelf _
  have h1 : algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hx * (Q.generator hc * Q.generator hc') ^ k) =
      algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (b * (Q.generator hc * Q.generator hc') ^ j) := by
    simp only at hbm
    rw [hρy, map_pow] at hbm
    rw [map_mul, map_mul, map_pow, map_pow]
    have hn : ((algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hc * Q.generator hc')) * (IsLocalization.Away.invSelf (S := Q.Chart hc hc') (Q.generator hc * Q.generator hc'))) ^ j = 1 := by rw [hGI, one_pow]
    linear_combination ((algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hc * Q.generator hc'))) ^ j * hbm - (algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hx)) * ((algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hc * Q.generator hc'))) ^ k * hn
  obtain ⟨⟨_, hl⟩, hl'⟩ := (IsLocalization.eq_iff_exists
    (Submonoid.powers (Q.generator hc * Q.generator hc')) (Q.Chart hc hc')).1 h1
  obtain ⟨l, rfl⟩ := (Submonoid.mem_powers_iff _ _).1 hl
  have hcoef : (algebraMap A K c * algebraMap A K c') ^ l * x * (algebraMap A K c * algebraMap A K c') ^ k = (algebraMap A K c * algebraMap A K c') ^ l * (algebraMap A K c * algebraMap A K c') ^ j * (b : AddMonoidAlgebra K (ℕ × ℕ)).coeff (k, k) := by
    have h2 := congrArg
      (fun f : Q.bigradedAlgebra => (f : AddMonoidAlgebra K (ℕ × ℕ)).coeff (((l, l) + (j, j)) + (k, k))) hl'
    simp only [MulMemClass.coe_mul, gen_pow_val', generator_val'] at h2
    rw [← mul_assoc, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
      mul_comm (b : AddMonoidAlgebra K (ℕ × ℕ)), ← mul_assoc, AddMonoidAlgebra.single_mul_single,
      AddMonoidAlgebra.coeff_single_mul_add, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at h2
    exact h2
  obtain ⟨hp, w, hw, hρw⟩ := exists_chartMap_eq' hR hX k (coeff_mem_smul_piece' Q IS hb (k, k))
  have e : Q.generator hx * (Q.generator hc * Q.generator hc') ^ (k + l) =
      Q.generator hp * (Q.generator hc * Q.generator hc') ^ (j + l) := by
    apply Subtype.ext
    rw [MulMemClass.coe_mul, MulMemClass.coe_mul, gen_pow_val', gen_pow_val', generator_val', generator_val',
      AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single]
    congr 1
    · ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega
    · linear_combination hcoef
  have e' := congrArg (algebraMap Q.bigradedAlgebra (Q.Chart hc hc')) e
  rw [map_mul, map_mul, map_pow, map_pow] at e'
  have hn1 : ((algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hc * Q.generator hc')) * (IsLocalization.Away.invSelf (S := Q.Chart hc hc') (Q.generator hc * Q.generator hc'))) ^ (k + l) = 1 := by rw [hGI, one_pow]
  have hn2 : ((algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hc * Q.generator hc')) * (IsLocalization.Away.invSelf (S := Q.Chart hc hc') (Q.generator hc * Q.generator hc'))) ^ (j + l) = 1 := by rw [hGI, one_pow]
  have hwy : ρ w = ρ y := by
    rw [hρw, hρy]
    linear_combination (-((IsLocalization.Away.invSelf (S := Q.Chart hc hc') (Q.generator hc * Q.generator hc')) ^ (j + k + l))) * e' + (algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hx)) * (IsLocalization.Away.invSelf (S := Q.Chart hc hc') (Q.generator hc * Q.generator hc')) ^ j * hn1 - (algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hp)) * (IsLocalization.Away.invSelf (S := Q.Chart hc hc') (Q.generator hc * Q.generator hc')) ^ k * hn2
  rw [← hX.1 hwy]
  exact hw

end

end

end Desingularization.FunctorialResolution.ChainConstruction
