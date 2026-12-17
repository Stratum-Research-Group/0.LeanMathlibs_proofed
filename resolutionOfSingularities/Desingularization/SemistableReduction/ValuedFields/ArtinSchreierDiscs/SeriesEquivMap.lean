import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.SeriesFractionField
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.AmbientAlgebraicClosure
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.CompletedSubfield
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves (IsBounded supNorm)
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

lemma supNorm_map {σ : Type} {A B : Type u} [NormedField A] [NormedField B] (φ : A →+* B)
    (h : ∀ x, ‖φ x‖ = ‖x‖) (f : MvPowerSeries σ A) : supNorm (map φ f) = supNorm f := by
  unfold supNorm; congr 1; funext I; rw [coeff_map, h]

lemma hasBoundedCoeffs_map {σ : Type} {A B : Type u} [NormedField A] [NormedField B] (φ : A →+* B)
    (h : ∀ x, ‖φ x‖ = ‖x‖) {f : MvPowerSeries σ A} (hf : IsBounded f) : IsBounded (map φ f) := by
  obtain ⟨C, hC⟩ := hf; exact ⟨C, fun I => by rw [coeff_map, h]; exact hC I⟩

noncomputable def equivMap {P Q : Type u} [Field P] [Field Q] (f : P →+* Q) (N₀ : Subfield P) :
    N₀ ≃+* N₀.map f :=
  RingEquiv.ofBijective ((f.comp N₀.subtype).codRestrict (N₀.map f)
    (fun x => Subfield.mem_map.2 ⟨x, x.2, rfl⟩)) ⟨fun x y hxy => by
      apply Subtype.ext
      have := congrArg Subtype.val hxy
      exact f.injective this, fun y => by
      obtain ⟨x, hx, hxy⟩ := Subfield.mem_map.1 y.2
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩

lemma equivMap_apply {P Q : Type u} [Field P] [Field Q] (f : P →+* Q) (N₀ : Subfield P) (x : N₀) :
    ((equivMap f N₀ x : N₀.map f) : Q) = f x := rfl

theorem exists_formalPowerSeries_of {k : Type u} [Field k] (hA : AdditiveCurves.amalgamation.{u}) (hB : HullDynamics.largeExtension k) : ExistsSeriesField k := by
  intro P _ _ _ N₀ hbig _hcl
  let g₁ : N₀ →+* seriesFunction N₀ := (substitutionMap N₀).comp (seriesCoeff N₀)
  let g₂ : N₀ →+* P := N₀.subtype
  obtain ⟨S, _, _, _, _, f₁, f₂, hf₁, hf₂, hc⟩ :=
    hA N₀ (seriesFunction N₀) P g₁ g₂ (fun x => ⟨norm_psi_constant N₀ x, rfl⟩)
  letI : Algebra k S := (f₂.comp (algebraMap k P)).toAlgebra
  obtain ⟨Q, _, _, _, i, hbQ, hiso, hcard⟩ := hB S
    ((max Cardinal.aleph0 (Cardinal.mk (seriesFunction N₀))) ^ Cardinal.aleph0)
  let f₂' : P →ₐ[k] S := { f₂ with commutes' := fun c => rfl }
  have hEi : ∀ x, ‖(i.comp f₂') x‖ = ‖x‖ := fun x => by
    show ‖i (f₂ x)‖ = ‖x‖
    rw [hiso, hf₂]
  let E : AffineSemistableModels.FieldExtensionData k P := { Q := Q, big := hbQ, i := i.comp f₂', iso := hEi }
  let j : seriesFunction N₀ →+* Q := (i : S →+* Q).comp f₁
  have hj : ∀ x, ‖j x‖ = ‖x‖ := fun x => by
    show ‖i (f₁ x)‖ = ‖x‖
    rw [hiso, hf₁]
  let N : Subfield Q := j.fieldRange.topologicalClosure
  let eN := equivMap (E.i : P →+* E.Q) N₀
  have heN : ∀ x, ‖eN.symm x‖ = ‖x‖ := fun x => by
    conv_rhs => rw [← eN.apply_symm_apply x]
    exact (E.iso _).symm
  let e : N₀.map (E.i : P →+* E.Q) →+* N₀ := eN.symm.toRingHom
  have he : ∀ x, ‖e x‖ = ‖x‖ := heN
  let ζ : {f : PowerSeries (N₀.map (E.i : P →+* E.Q)) // IsBounded f} → Q :=
    fun f => j (substitutionMap N₀ ⟨map e f.1, hasBoundedCoeffs_map e he f.2⟩)
  refine ⟨E, N, ⟨SeriesFieldData.mk ζ ?_ ?_ ?_ ?_ ?_ ?_ (Subfield.isClosed_topologicalClosure _)⟩, ?_⟩
  · intro f
    exact Subfield.le_topologicalClosure _ ⟨_, rfl⟩
  · intro f g h hh
    show j (substitutionMap N₀ _) = j (substitutionMap N₀ _) + j (substitutionMap N₀ _)
    rw [← RingHom.map_add, ← RingHom.map_add]
    congr 2
    apply Subtype.ext
    simp only [Subring.coe_add]
    rw [hh, map_add]
  · intro f g h hh
    show j (substitutionMap N₀ _) = j (substitutionMap N₀ _) * j (substitutionMap N₀ _)
    rw [← map_mul, ← map_mul]
    congr 2
    apply Subtype.ext
    simp only [Subring.coe_mul]
    rw [hh, map_mul]
  · intro f
    show ‖j (substitutionMap N₀ _)‖ = _
    rw [hj, norm_inverseMap]
    exact supNorm_map e he f.1
  · intro c f hf
    have h1 : (⟨map e f.1, hasBoundedCoeffs_map e he f.2⟩ : IsBoundedSeries N₀) = seriesCoeff N₀ (e c) := by
      apply Subtype.ext
      show map e f.1 = PowerSeries.C (e c)
      rw [hf]
      exact map_C e c
    show j (substitutionMap N₀ _) = _
    rw [h1]
    have h2 : f₁ (g₁ (e c)) = f₂ (g₂ (e c)) := RingHom.congr_fun hc (e c)
    show i (f₁ (g₁ (e c))) = _
    rw [h2]
    show i (f₂ ((e c : N₀) : P)) = (c : Q)
    have h3 : ((eN (e c) : N₀.map (E.i : P →+* E.Q)) : Q) = (E.i : P →+* E.Q) ((e c : N₀) : P) :=
      equivMap_apply _ _ _
    have h4 : eN (e c) = c := eN.apply_symm_apply c
    rw [h4] at h3
    rw [h3]; rfl
  · intro x hx ε hε
    have hx' : x ∈ closure (j.fieldRange : Set Q) := hx
    obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 hx' ε hε
    obtain ⟨z, rfl⟩ := hy
    obtain ⟨a, b, rfl⟩ := exists_eq_substitutionMap_div N₀ z
    have hback : ∀ c : IsBoundedSeries N₀, map e (map eN.toRingHom (c : PowerSeries N₀)) = c := fun c => by
      rw [map_map]
      have : e.comp eN.toRingHom = RingHom.id _ := by
        exact RingHom.ext fun x => eN.symm_apply_apply x
      rw [this, map_id]; rfl
    refine ⟨⟨map eN.toRingHom a.1, hasBoundedCoeffs_map _ (fun x => (heN (eN x)).symm.trans
        (by rw [eN.symm_apply_apply])) a.2⟩,
      ⟨map eN.toRingHom b.1, hasBoundedCoeffs_map _ (fun x => (heN (eN x)).symm.trans
        (by rw [eN.symm_apply_apply])) b.2⟩, ?_⟩
    have ea : (⟨map e (map eN.toRingHom a.1), hasBoundedCoeffs_map e he (hasBoundedCoeffs_map _ (fun x => (heN (eN x)).symm.trans
        (by rw [eN.symm_apply_apply])) a.2)⟩ : IsBoundedSeries N₀) = a := Subtype.ext (hback a)
    have eb : (⟨map e (map eN.toRingHom b.1), hasBoundedCoeffs_map e he (hasBoundedCoeffs_map _ (fun x => (heN (eN x)).symm.trans
        (by rw [eN.symm_apply_apply])) b.2)⟩ : IsBoundedSeries N₀) = b := Subtype.ext (hback b)
    show ‖x - j (substitutionMap N₀ _) / j (substitutionMap N₀ _)‖ < ε
    rw [ea, eb, ← map_div₀, ← dist_eq_norm]
    exact hxy
  · have hN : Cardinal.mk (N : Set Q) ≤ (max Cardinal.aleph0 (Cardinal.mk (seriesFunction N₀))) ^ Cardinal.aleph0 := by
      have h1 : (N : Set Q) = closure (Set.range j) := by
        show closure (j.fieldRange : Set Q) = _
        rw [RingHom.coe_fieldRange]
      rw [h1]
      refine (mk_closure_le _).trans (Cardinal.power_le_power_right ?_)
      exact Cardinal.mk_range_le.trans (le_max_right _ _)
    refine ⟨lt_of_le_of_lt hN hcard, lt_of_le_of_lt ?_ hcard⟩
    exact (le_max_left _ _).trans (Cardinal.self_le_power _ Cardinal.one_le_aleph0)

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.CompletedSubfield
