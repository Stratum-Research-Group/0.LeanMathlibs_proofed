import Desingularization.SemistableReduction.SeriesFamilies.BallPresentations
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.CubeTorusCompatible
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

lemma hasCoeffsIn_mul {z : Subalgebra k K} {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (z : Set K) F)
    (hG : HasCoeffsIn (z : Set K) G) : HasCoeffsIn (z : Set K) (F * G) := fun d => by
  classical
  rw [coeff_mul]
  exact z.sum_mem fun p _ => z.mul_mem (hF _) (hG _)

lemma hasCoeffsIn_pow {z : Subalgebra k K} {F : MvPowerSeries σ K} (hF : HasCoeffsIn (z : Set K) F) (n : ℕ) :
    HasCoeffsIn (z : Set K) (F ^ n) := by
  classical
  induction n with
  | zero =>
    intro d
    rw [pow_zero, coeff_one]
    split_ifs
    · exact z.one_mem
    · exact z.zero_mem
  | succ n ih =>
    rw [pow_succ]
    exact hasCoeffsIn_mul ih hF

lemma hasCoeffsIn_C {z : Subalgebra k K} {c : K} (hc : c ∈ z) : HasCoeffsIn (z : Set K) (C c : MvPowerSeries σ K) :=
  fun d => by
    classical
    rw [coeff_C]
    split_ifs
    · exact hc
    · exact z.zero_mem

lemma spansFractionField_mono {A A' : Subalgebra k K} (h : SpansFractionField A) (hle : A ≤ A') : SpansFractionField A' := fun x => by
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := h x
  exact ⟨a, hle ha, b, hle hb, hb0, rfl⟩

def fractionField (A : Subalgebra k K) : IntermediateField k K where
  carrier := {x | ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b}
  mul_mem' := by
    rintro _ _ ⟨a, ha, b, hb, hb0, rfl⟩ ⟨a', ha', b', hb', hb0', rfl⟩
    exact ⟨a * a', A.mul_mem ha ha', b * b', A.mul_mem hb hb', mul_ne_zero hb0 hb0', by rw [div_mul_div_comm]⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, b, hb, hb0, rfl⟩ ⟨a', ha', b', hb', hb0', rfl⟩
    exact ⟨a * b' + b * a', A.add_mem (A.mul_mem ha hb') (A.mul_mem hb ha'), b * b', A.mul_mem hb hb',
      mul_ne_zero hb0 hb0', by rw [div_add_div _ _ hb0 hb0']⟩
  algebraMap_mem' := fun c => ⟨algebraMap k K c, A.algebraMap_mem c, 1, A.one_mem, one_ne_zero, by rw [div_one]⟩
  inv_mem' := by
    rintro _ ⟨a, ha, b, hb, hb0, rfl⟩
    by_cases ha0 : a = 0
    · exact ⟨0, A.zero_mem, 1, A.one_mem, one_ne_zero, by simp [ha0]⟩
    · exact ⟨b, hb, a, ha, ha0, by rw [inv_div]⟩

lemma spansFractionField_of_adjoin_eq_top {K' : Type u} [Field K'] [Algebra k K'] (i : K →ₐ[k] K') {ι : Type} (v : ι → K')
    (hgen : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤) (x : Subalgebra k K) (hx : SpansFractionField x)
    (A : Subalgebra k K') (hxA : ∀ f ∈ x, i f ∈ A) (hv : ∀ a, v a ∈ A) : SpansFractionField A := by
  intro y
  have hle : IntermediateField.adjoin k (Set.range i ∪ Set.range v) ≤ fractionField A := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ (⟨f, rfl⟩ | ⟨a, rfl⟩)
    · obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hx f
      exact ⟨i a, hxA a ha, i b, hxA b hb, (map_ne_zero i).mpr hb0, by rw [map_div₀]⟩
    · exact ⟨v a, hv a, 1, A.one_mem, one_ne_zero, by rw [div_one]⟩
  rw [hgen] at hle
  exact hle (IntermediateField.mem_top (x := y))

lemma isPoint_of_mem_of_isNormalVariety {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) {R : Subalgebra k K} (hR : R ∈ W) : IsPoint R := by
  obtain ⟨⟨s, -, -, hs, hWs⟩, -⟩ := hW
  rw [hWs] at hR
  simp only [Set.mem_iUnion] at hR
  obtain ⟨A, hA, hRA⟩ := hR
  exact ⟨A, hs A hA, hRA⟩

lemma isOpenSubspace_self {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) : Desingularization.LogRegularModels.IsOpenSubspace W W := by
  refine ⟨subset_rfl, fun R hR => ?_⟩
  obtain ⟨⟨s, -, -, hs, hWs⟩, -⟩ := hW
  have hR' := hR
  rw [hWs] at hR'
  simp only [Set.mem_iUnion] at hR'
  obtain ⟨A, hA, hRA⟩ := hR'
  refine ⟨A, hs A hA, hRA, ?_⟩
  rw [hWs]
  exact Set.subset_biUnion_of_mem (u := fun A => Desingularization.LogRegularModels.spec A) hA

lemma hasCenter_of_dominates {w : Desingularization.LogRegularModels.SeminormPoint k K} {z R : Subalgebra k K} (hw : w.HasCenter z) (hd : Desingularization.LogRegularModels.Dominates z R) : w.HasCenter R := by
  refine ⟨hd.1.trans hw.1, fun f hf => ⟨(hw.2 f (hd.1 hf)).1, ?_⟩⟩
  rw [(hw.2 f (hd.1 hf)).2]
  constructor
  · intro h hu
    exact h ⟨hd.1 hu.1, hu.2.1, hd.1 hu.2.2⟩
  · intro h hu
    exact (hd.2 ⟨hf, h⟩).2 hu

end

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K')

lemma isUnitIn_comap {z : Subalgebra k K'} {f : K} (h : Desingularization.LogRegularModels.IsUnitIn z (i f)) : Desingularization.LogRegularModels.IsUnitIn (z.comap i) f := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, fun hf => h2 (by rw [hf, map_zero]), ?_⟩
  change i f⁻¹ ∈ z
  rwa [map_inv₀]

lemma isLocalSubalgebra_comap {z : Subalgebra k K'} (hz : IsLocalSubalgebra z) : IsLocalSubalgebra (z.comap i) := by
  intro f hf
  rcases hz (i f) hf with h | h
  · exact Or.inl (isUnitIn_comap i h)
  · right
    apply isUnitIn_comap i
    rwa [map_sub, map_one]

lemma dominates_comap {z : Subalgebra k K'} {x : Subalgebra k K} (hd : Desingularization.LogRegularModels.Dominates z (x.map i)) :
    Desingularization.LogRegularModels.Dominates (z.comap i) x := by
  refine ⟨fun f hf => hd.1 (Subalgebra.mem_map.mpr ⟨f, hf, rfl⟩),
    fun f ⟨hfx, hfu⟩ => ⟨hd.1 (Subalgebra.mem_map.mpr ⟨f, hfx, rfl⟩), ?_⟩⟩
  intro ⟨h1, h2, h3⟩
  have hmap : ¬ Desingularization.LogRegularModels.IsUnitIn (x.map i) (i f) := by
    rintro ⟨-, h0, hinv⟩
    obtain ⟨g, hg, hgi⟩ := Subalgebra.mem_map.mp hinv
    rw [← map_inv₀] at hgi
    have := i.toRingHom.injective hgi
    subst this
    exact hfu ⟨hfx, fun hf0 => h0 (by rw [hf0, map_zero]), hg⟩
  have := hd.2 ⟨Subalgebra.mem_map.mpr ⟨f, hfx, rfl⟩, hmap⟩
  exact this.2 ⟨h1, (map_ne_zero i).mpr h2, by rw [← map_inv₀]; exact h3⟩

end
end Desingularization.SemistableReduction.BallFamilies.CubeTorusCompatible
