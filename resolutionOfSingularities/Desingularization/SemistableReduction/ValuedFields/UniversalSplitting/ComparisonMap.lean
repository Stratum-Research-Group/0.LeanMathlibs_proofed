import Desingularization.SemistableReduction.ValuedFields.UniversalSplitting.IteratedSubring
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.TransformedBasis
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SupNorm
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.IteratedComparisonMap
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : ChartDatum p η t (j + 1) hj .flat} {W : FlowDatum Y} {Z : InitialData W}
  {T : Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ReductionSetting p (Z.E.i.comp η) n 1 (j + 1)}

lemma exists_threshold (hT : Z.CompatibleSetting T) (x : T.KK) : (x : Z.E.Q) ∈ Z.N := by rw [← hT.KK]; exact x.2

lemma taylor_eq (hT : Z.CompatibleSetting T) (x : T.KK) : T.taylorExpansion x = Z.taylorExpansion ⟨x, exists_threshold hT x⟩ := hT.taylorExpansion x _ rfl

lemma taylor_mem (hT : Z.CompatibleSetting T) (x : T.KK) (I : Fin n ⊕ Fin 1 →₀ ℕ) : coeff I (T.taylorExpansion x) ∈ T.KK := by
  rw [taylor_eq hT]; exact (SetLike.ext_iff.1 hT.KK _).2 (Z.taylorExpansion_mem _ I)

noncomputable def psiField (hT : Z.CompatibleSetting T) (x : T.KK) : PowerSeries T.KK :=
  PowerSeries.mk fun m => ⟨coeff (Finsupp.single (Sum.inr 0) m) (T.taylorExpansion x), taylor_mem hT x _⟩

lemma map_series_base (hT : Z.CompatibleSetting T) (x : T.KK) : PowerSeries.map T.KK.subtype (psiField hT x) = projection (T.taylorExpansion x) := by
  ext m
  rw [PowerSeries.coeff_map, coeff_projection]
  simp [psiField]

lemma map_sub_injective {F : Type u} [Field F] (S : Subfield F) :
    Function.Injective (PowerSeries.map S.subtype) := by
  intro a b h
  ext m
  have := congrArg (PowerSeries.coeff m) h
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map] at this
  exact this

noncomputable def psiResidue (hT : Z.CompatibleSetting T) : T.KK →+* PowerSeries T.KK where
  toFun := psiField hT
  map_one' := map_sub_injective _ (by rw [map_series_base, map_one, map_one, map_one])
  map_mul' x y := map_sub_injective _ (by rw [map_series_base, map_mul, map_mul, map_mul, map_series_base, map_series_base])
  map_zero' := map_sub_injective _ (by rw [map_series_base, map_zero, map_zero, map_zero])
  map_add' x y := map_sub_injective _ (by rw [map_series_base, map_add, map_add, map_add, map_series_base, map_series_base])

lemma map_series (hT : Z.CompatibleSetting T) (x : T.KK) :
    PowerSeries.map T.KK.subtype (psiResidue hT x) = projection (T.taylorExpansion x) := map_series_base hT x

lemma coeff_series (hT : Z.CompatibleSetting T) (x : T.KK) (m : ℕ) :
    ((PowerSeries.coeff m (psiResidue hT x) : T.KK) : Z.E.Q) = coeff (Finsupp.single (Sum.inr 0) m) (T.taylorExpansion x) := by
  simp [psiResidue, psiField]

lemma norm_coeff_series (hT : Z.CompatibleSetting T) (x : T.KK) (m : ℕ) : ‖PowerSeries.coeff m (psiResidue hT x)‖ ≤ ‖x‖ := by
  show ‖((PowerSeries.coeff m (psiResidue hT x) : T.KK) : Z.E.Q)‖ ≤ ‖(x : Z.E.Q)‖
  rw [coeff_series]; exact T.taylorExpansion_le x _

lemma coeff_zero_series (hT : Z.CompatibleSetting T) (x : T.KK) : PowerSeries.coeff 0 (psiResidue hT x) = x := by
  apply Subtype.ext
  rw [coeff_series, Finsupp.single_zero, coeff_zero_eq_constantCoeff_apply, T.taylorExpansion_coeff]

lemma projection_taylor_generator (hT : Z.CompatibleSetting T) (x : Y.T.KK) (hx : Z.E.i (x : P) ∈ T.KK) :
    projection (T.taylorExpansion ⟨_, hx⟩) = PowerSeries.C (Z.E.i (x : P)) := by
  rw [taylor_eq hT, Z.tay₀ x _ rfl]
  have hfun : (Sum.elim (fun m => (X (Sum.inl m) : MvPowerSeries (Fin n ⊕ Fin 1) Z.E.Q)) Fin.elim0) =
      fun m => (X (Sum.inl ((Sum.elim id Fin.elim0 : Fin n ⊕ Fin 0 → Fin n) m)) :
        MvPowerSeries (Fin n ⊕ Fin 1) Z.E.Q) := by
    funext m; rcases m with m | m
    · rfl
    · exact m.elim0
  have hinj : Function.Injective (Sum.elim id Fin.elim0 : Fin n ⊕ Fin 0 → Fin n) := by
    intro a b h
    rcases a with a | a
    · rcases b with b | b
      · simpa using h
      · exact b.elim0
    · exact a.elim0
  rw [hfun, projection_subst_inl _ hinj, constantCoeff_map, Y.T.taylorExpansion_coeff]
  rfl

lemma series_generator (hT : Z.CompatibleSetting T) (x : Y.T.KK) (hx : Z.E.i (x : P) ∈ T.KK) :
    psiResidue hT ⟨_, hx⟩ = PowerSeries.C ⟨_, hx⟩ := by
  apply map_sub_injective
  rw [map_series, projection_taylor_generator hT x hx, PowerSeries.map_C]
  rfl

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.IteratedComparisonMap

namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.IteratedComparisonMap
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : ChartDatum p η t (j + 1) hj .flat} {W : FlowDatum Y} {Z : InitialData W}
  {T : Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ReductionSetting p (Z.E.i.comp η) n 1 (j + 1)}

lemma projection_C {R : Type u} [CommRing R] {α : Type} (c : R) :
    projection (C c : MvPowerSeries (α ⊕ Fin 1) R) = PowerSeries.C c := by
  classical
  ext m
  rw [coeff_projection, coeff_C, PowerSeries.coeff_C]
  simp [Finsupp.single_eq_zero]

lemma projection_X {R : Type u} [CommRing R] {α : Type} :
    projection (X (Sum.inr 0) : MvPowerSeries (α ⊕ Fin 1) R) = PowerSeries.X := by
  classical
  ext m
  rw [coeff_projection, coeff_X, PowerSeries.coeff_X]
  by_cases hm : m = 1
  · subst hm; simp
  · rw [if_neg hm, if_neg]
    intro h
    exact hm (Finsupp.single_injective (Sum.inr 0) h)

lemma mem_thresholdSet (x : Y.T.KK) : Z.E.i (x : P) ∈ Z.N₀ := by
  rw [Z.N₀_eq]; exact Subfield.mem_map.2 ⟨x, x.2, rfl⟩

lemma comparisonMap_C (x : Y.T.K') (hx : W.ψ x = PowerSeries.C x) : Z.κ x = Z.E.i (x : P) := by
  have hm : Z.E.i (x : P) ∈ Z.N₀ := mem_thresholdSet (Z := Z) ⟨x, Y.T.le₂ x.2⟩
  let f : {f : PowerSeries Z.N₀ // IsBounded f} := ⟨PowerSeries.C ⟨_, hm⟩, SeriesComposition.hasBoundedCoeffs_C _⟩
  rw [Z.κ_eq x f ?_, Z.Z.cst ⟨_, hm⟩ f rfl]
  intro m
  rw [hx]
  rcases Nat.eq_zero_or_pos m with rfl | hm'
  · simp [f]
  · simp [f, PowerSeries.coeff_C, hm'.ne']

lemma comparisonMap_param (x : Y.T.K') (hx : W.ψ x = PowerSeries.C x + PowerSeries.C W.lam * PowerSeries.X) :
    Z.κ x = Z.E.i (x : P) - Z.E.i (W.lam : P) * Z.b₀ := by
  have hm : Z.E.i (x : P) ∈ Z.N₀ := mem_thresholdSet (Z := Z) ⟨x, Y.T.le₂ x.2⟩
  have hl : -Z.E.i (W.lam : P) ∈ Z.N₀ := neg_mem (mem_thresholdSet (Z := Z) ⟨W.lam, Y.T.le₂ W.lam.2⟩)
  let a : Z.N₀ := ⟨_, hm⟩
  let l : Z.N₀ := ⟨_, hl⟩
  let fa : {f : PowerSeries Z.N₀ // IsBounded f} := ⟨PowerSeries.C a, SeriesComposition.hasBoundedCoeffs_C _⟩
  let fl : {f : PowerSeries Z.N₀ // IsBounded f} := ⟨PowerSeries.C l, SeriesComposition.hasBoundedCoeffs_C _⟩
  let fX : {f : PowerSeries Z.N₀ // IsBounded f} := ⟨PowerSeries.X, SeriesComposition.hasBoundedCoeffs_X ()⟩
  let fm : {f : PowerSeries Z.N₀ // IsBounded f} := ⟨PowerSeries.C l * PowerSeries.X, SeriesComposition.hasBoundedCoeffs_mul fl.2 fX.2⟩
  let f : {f : PowerSeries Z.N₀ // IsBounded f} :=
    ⟨PowerSeries.C a + PowerSeries.C l * PowerSeries.X, SeriesComposition.hasBoundedCoeffs_add fa.2 fm.2⟩
  have e1 : Z.Z.ζ f = Z.Z.ζ fa + Z.Z.ζ fm := Z.Z.add fa fm f rfl
  have e2 : Z.Z.ζ fm = Z.Z.ζ fl * Z.Z.ζ fX := Z.Z.mul fl fX fm rfl
  rw [Z.κ_eq x f ?_, e1, e2, Z.Z.cst a fa rfl, Z.Z.cst l fl rfl, Z.b₀_eq fX rfl]
  · simp only [a, l]; ring
  · intro m
    rw [hx]
    rcases Nat.lt_trichotomy m 1 with h | rfl | h
    · have : m = 0 := by omega
      subst this
      simp [f, a]
    · simp [f, l, PowerSeries.coeff_C]
    · have h0 : m ≠ 0 := by omega
      have h1 : m ≠ 1 := by omega
      simp [f, PowerSeries.coeff_C, PowerSeries.coeff_X, h0, h1]

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.IteratedComparisonMap

namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.IteratedComparisonMap
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : ChartDatum p η t (j + 1) hj .flat} {W : FlowDatum Y} {Z : InitialData W}
  {T : Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ReductionSetting p (Z.E.i.comp η) n 1 (j + 1)}

lemma threshold_le (c : Z.E.Q) (hc : c ∈ Z.N₀) : c ∈ Z.N := by
  have h := Z.Z.mem ⟨PowerSeries.C ⟨c, hc⟩, SeriesComposition.hasBoundedCoeffs_C _⟩
  rwa [Z.Z.cst ⟨c, hc⟩ _ rfl] at h

lemma generator_mem_subfield (hT : Z.CompatibleSetting T) (x : Y.T.KK) : Z.E.i (x : P) ∈ T.KK :=
  (SetLike.ext_iff.1 hT.KK _).2 (threshold_le _ (mem_thresholdSet x))

lemma basePoint_mem_subfield (hT : Z.CompatibleSetting T) : (Z.b₀ : Z.E.Q) ∈ T.KK := (SetLike.ext_iff.1 hT.KK _).2 Z.b₀.2

lemma taylor_basePoint (hT : Z.CompatibleSetting T) (hb : (Z.b₀ : Z.E.Q) ∈ T.KK) :
    T.taylorExpansion ⟨_, hb⟩ = C (Z.b₀ : Z.E.Q) + X (Sum.inr 0) := by
  rw [taylor_eq hT]
  have : (⟨((⟨_, hb⟩ : T.KK) : Z.E.Q), exists_threshold hT _⟩ : Z.N) = Z.ε (Sum.inr 0) := by
    rw [Z.ε_eq.2 0]
  rw [this, Z.taylorExpansion_approx, Z.ε_eq.2 0]

lemma projection_taylor_basePoint (hT : Z.CompatibleSetting T) (hb : (Z.b₀ : Z.E.Q) ∈ T.KK) :
    projection (T.taylorExpansion ⟨_, hb⟩) = PowerSeries.C (Z.b₀ : Z.E.Q) + PowerSeries.X := by
  rw [taylor_basePoint hT hb, map_add, projection_C, projection_X]

lemma comparisonMap_mem (hT : Z.CompatibleSetting T) (x : Y.T.K') : Z.κ x ∈ T.K' :=
  (SetLike.ext_iff.1 hT.K' _).2 ⟨x, rfl⟩

noncomputable def residueFieldMap (hT : Z.CompatibleSetting T) : Y.T.K' →+* T.KK where
  toFun x := ⟨Z.κ x, T.le₂ (comparisonMap_mem hT x)⟩
  map_one' := Subtype.ext (map_one Z.κ)
  map_mul' x y := Subtype.ext (map_mul Z.κ x y)
  map_zero' := Subtype.ext (map_zero Z.κ)
  map_add' x y := Subtype.ext (map_add Z.κ x y)

lemma valuation_comparisonMap (hT : Z.CompatibleSetting T) (x : Y.T.K') : ((residueFieldMap hT x : T.KK) : Z.E.Q) = Z.κ x := rfl

lemma comparisonMap_scalar : Z.κ W.lam = Z.E.i (W.lam : P) := comparisonMap_C W.lam (W.point_invariant W.lam W.lam_mem.1)

theorem comparisonMap_apply [hp : Fact p.Prime] [CharP Z.E.Q p] (hT : Z.CompatibleSetting T)
    (tt : Fin (j + 1) → Y.T.K') (htt : ∀ m, (tt m : P) = η (t (Fin.castLE hj m)))
    (hdec : ∀ x : Y.T.K', ∃ c : (Fin (j + 1) → Fin p) → Y.T.K', x = ∑ I, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial tt I * c I ^ p) :
    (PowerSeries.map T.KK.subtype).comp ((psiResidue hT).comp (residueFieldMap hT)) =
      (PowerSeries.map Z.κ).comp ((PowerSeries.rescale (-1 : Y.T.K')).comp W.ψ) := by
  refine eq_of_pullback_eq (p := p) tt (fun x => hdec x) _ _ ?_ ?_
  · intro x
    simp only [RingHom.comp_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_map, PowerSeries.coeff_rescale, coeff_zero_series, pow_zero, one_mul, W.const]
    rfl
  intro m
  simp only [RingHom.comp_apply]
  rw [map_series]
  by_cases hm : m = Fin.last j
  · have hs : (tt m : P) = η (pointSection t hj) := by rw [htt, hm]; rfl
    have hψ := W.mv (tt m) hs
    have hκ := comparisonMap_param (Z := Z) (tt m) hψ
    have ha := generator_mem_subfield hT ⟨tt m, Y.T.le₂ (tt m).2⟩
    have hl := generator_mem_subfield hT ⟨W.lam, Y.T.le₂ W.lam.2⟩
    have hb := basePoint_mem_subfield hT
    have e : residueFieldMap hT (tt m) = ⟨_, ha⟩ - ⟨_, hl⟩ * ⟨_, hb⟩ := Subtype.ext (by
      rw [valuation_comparisonMap, hκ]; rfl)
    rw [e, map_sub, map_mul, map_sub, map_mul, projection_taylor_generator hT _ ha, projection_taylor_generator hT _ hl, projection_taylor_basePoint hT hb, hψ]
    ext i
    simp only [map_add, map_mul, map_sub, PowerSeries.coeff_map, PowerSeries.coeff_rescale,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_C, PowerSeries.coeff_X]
    rcases Nat.lt_trichotomy i 1 with h | rfl | h
    · obtain rfl : i = 0 := by omega
      simp [hκ]
    · simp [comparisonMap_scalar]
    · have h0 : i ≠ 0 := by omega
      have h1 : i ≠ 1 := by omega
      simp [h0, h1]
      obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      rw [PowerSeries.coeff_succ_mul_X]
      simp [PowerSeries.coeff_map, PowerSeries.coeff_rescale, PowerSeries.coeff_C,
        show i' ≠ 0 by omega]
  · have hlt : (m : ℕ) < j := by
      have h1 := m.isLt
      have h2 : (m : ℕ) ≠ j := fun h => hm (Fin.ext (by simp [h]))
      omega
    have hmem : t (Fin.castLE hj m) ∈ chartBasis k t j :=
      IntermediateField.subset_adjoin k _ ⟨Fin.castLE hj m, by simpa using hlt, rfl⟩
    have hψ := W.base_invariant (tt m) _ hmem (htt m)
    have hκ := comparisonMap_C (Z := Z) (tt m) hψ
    have ha := generator_mem_subfield hT ⟨tt m, Y.T.le₂ (tt m).2⟩
    have e : residueFieldMap hT (tt m) = ⟨_, ha⟩ := Subtype.ext (by rw [valuation_comparisonMap, hκ])
    rw [e, projection_taylor_generator hT _ ha, hψ]
    ext i
    simp only [PowerSeries.coeff_map, PowerSeries.coeff_rescale, PowerSeries.coeff_C]
    rcases Nat.eq_zero_or_pos i with rfl | h
    · simp [hκ]
    · simp [h.ne']

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.IteratedComparisonMap
