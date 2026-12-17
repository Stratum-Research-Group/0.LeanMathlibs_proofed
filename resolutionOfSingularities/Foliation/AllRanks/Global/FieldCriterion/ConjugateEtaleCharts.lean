import Foliation.AllRanks.Global.FieldCriterion.RootChartBookkeepingGeneric

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep LocalGoodness Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

variable (K : IntermediateField k E)

theorem mem_autImage_iff (σ : E ≃ₐ[K] E) (D : Subalgebra k E) (x : E) : x ∈ Stages.autImage K σ D ↔ σ.symm x ∈ D := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    show σ.symm (σ y) ∈ D
    rw [σ.symm_apply_apply]; exact hy
  · intro hx
    exact ⟨σ.symm x, hx, σ.apply_symm_apply x⟩

theorem autImage_trans (σ τ : E ≃ₐ[K] E) (D : Subalgebra k E) :
    Stages.autImage K (τ.trans σ) D = Stages.autImage K σ (Stages.autImage K τ D) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨τ y, ⟨y, hy, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨y, hy, rfl⟩

def idealSmap (σ : E ≃ₐ[K] E) {D : Subalgebra k E} (I : Ideal D) : Ideal (Stages.autImage K σ D) :=
  I.comap ((((σ.symm.toAlgHom.restrictScalars k).comp (Stages.autImage K σ D).val).codRestrict D
    (fun x => (mem_autImage_iff K σ D x).1 x.2)) : Stages.autImage K σ D →ₐ[k] D)

theorem idealSmap_isPrime (σ : E ≃ₐ[K] E) {D : Subalgebra k E} {I : Ideal D} (hI : I.IsPrime) :
    (idealSmap K σ I).IsPrime := Ideal.IsPrime.comap _

theorem mem_idealSet_idealSmap (σ : E ≃ₐ[K] E) {D : Subalgebra k E} (I : Ideal D) (x : E) :
    x ∈ Stages.idealSet (idealSmap K σ I) ↔ σ.symm x ∈ Stages.idealSet I := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, hy, rfl⟩
  · rintro ⟨y, hy, hyx⟩
    have hxD : x ∈ Stages.autImage K σ D := (mem_autImage_iff K σ D x).2 (hyx ▸ y.2)
    refine ⟨⟨x, hxD⟩, ?_, rfl⟩
    show (⟨σ.symm x, _⟩ : D) ∈ I
    have : (⟨σ.symm x, (mem_autImage_iff K σ D x).1 hxD⟩ : D) = y := Subtype.ext hyx.symm
    rw [this]; exact hy

theorem awayE_autImage (σ : E ≃ₐ[K] E) (D : Subalgebra k E) (g : E) :
    Stages.awayE (Stages.autImage K σ D) (σ g) = Stages.autImage K σ (Stages.awayE D g) := by
  unfold Stages.awayE Stages.autImage
  rw [AlgHom.map_adjoin, Set.image_union, Set.image_singleton]
  congr 2
  show {(σ g)⁻¹} = {σ g⁻¹}
  rw [map_inv₀]

theorem isEtaleOver_autImage (σ : E ≃ₐ[K] E) {A D : Subalgebra k E} (h : Stages.IsEtaleOver A D) :
    Stages.IsEtaleOver (Stages.autImage K σ A) (Stages.autImage K σ D) := by
  obtain ⟨hAD, he⟩ := h
  have hle : Stages.autImage K σ A ≤ Stages.autImage K σ D := Subalgebra.map_mono hAD
  refine ⟨hle, ?_⟩
  let f : E →ₐ[k] E := σ.toAlgHom.restrictScalars k
  have hf : Function.Injective f := σ.injective
  let eA : A ≃ₐ[k] Stages.autImage K σ A := Subalgebra.equivMapOfInjective A f hf
  let eD : D ≃ₐ[k] Stages.autImage K σ D := Subalgebra.equivMapOfInjective D f hf
  letI iAD : Algebra A D := (Subalgebra.inclusion hAD).toRingHom.toAlgebra
  letI iS : Algebra (Stages.autImage K σ A) (Stages.autImage K σ D) := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  letI iA1 : Algebra A (Stages.autImage K σ A) := eA.toRingEquiv.toRingHom.toAlgebra
  letI iA2 : Algebra A (Stages.autImage K σ D) := ((Subalgebra.inclusion hle).toRingHom.comp eA.toRingEquiv.toRingHom).toAlgebra
  haveI : IsScalarTower A (Stages.autImage K σ A) (Stages.autImage K σ D) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.Etale A D := he
  let e1 : A ≃ₐ[A] Stages.autImage K σ A := AlgEquiv.ofRingEquiv (f := eA.toRingEquiv) (fun _ => rfl)
  let e2 : D ≃ₐ[A] Stages.autImage K σ D := AlgEquiv.ofRingEquiv (f := eD.toRingEquiv) (fun _ => rfl)
  haveI : Algebra.Etale A (Stages.autImage K σ A) := Algebra.Etale.of_equiv e1
  haveI : Algebra.Etale A (Stages.autImage K σ D) := Algebra.Etale.of_equiv e2
  exact Algebra.Etale.of_restrictScalars A (Stages.autImage K σ A) (Stages.autImage K σ D)

theorem isEtaleOverAt_autImage (σ : E ≃ₐ[K] E) {A D : Subalgebra k E} {I : Ideal D}
    (h : Stages.IsEtaleOverAt A D (Stages.idealSet I)) :
    Stages.IsEtaleOverAt (Stages.autImage K σ A) (Stages.autImage K σ D) (Stages.idealSet (idealSmap K σ I)) := by
  obtain ⟨hAD, g, hg, hgI, he⟩ := h
  refine ⟨Subalgebra.map_mono hAD, σ g, ⟨g, hg, rfl⟩, ?_, ?_⟩
  · rw [mem_idealSet_idealSmap, σ.symm_apply_apply]; exact hgI
  · rw [awayE_autImage]; exact isEtaleOver_autImage K σ he

theorem etChartConjugateIsEtChart : EtChartConjugateIsEtChart K := by
  intro CS B σ hB
  refine ⟨Stages.isNormalDomE_autImage K σ hB.1, fun a => ?_, fun Q' hQ' => ?_⟩
  · obtain ⟨x, hx, y, hy, hy0, hxy⟩ := hB.2.1 a
    refine ⟨σ x, ⟨x, hx, rfl⟩, σ y, ⟨y, hy, rfl⟩, (map_ne_zero σ).2 hy0, ?_⟩
    rw [← map_div₀, ← hxy]; exact (σ.commutes a).symm
  · let φ : B →ₐ[k] Stages.autImage K σ B :=
      ((σ.toAlgHom.restrictScalars k).comp B.val).codRestrict (Stages.autImage K σ B) (fun b => ⟨b, b.2, rfl⟩)
    let Q : Ideal B := Q'.comap φ
    have hQ : Q.IsPrime := Ideal.IsPrime.comap φ
    have hQmem : ∀ x : E, x ∈ Stages.idealSet Q ↔ x ∈ B ∧ σ x ∈ Stages.idealSet Q' := by
      intro x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y.2, ⟨φ y, hy, rfl⟩⟩
      · rintro ⟨hx, z, hz, hzx⟩
        refine ⟨⟨x, hx⟩, ?_, rfl⟩
        show φ ⟨x, hx⟩ ∈ Q'
        have : φ ⟨x, hx⟩ = z := Subtype.ext hzx.symm
        rw [this]; exact hz
    obtain ⟨c, τ, B'', Q'', hQ''p, hBB'', hτB'', hn, htr, hEt1, hEt2⟩ := hB.2.2 Q hQ
    refine ⟨c, τ.trans σ, Stages.autImage K σ B'', idealSmap K σ Q'', idealSmap_isPrime K σ hQ''p,
      Subalgebra.map_mono hBB'', ?_, Stages.isNormalDomE_autImage K σ hn, ?_, isEtaleOverAt_autImage K σ hEt1, ?_⟩
    · rw [autImage_trans]; exact Subalgebra.map_mono hτB''
    · ext x
      rw [Set.mem_inter_iff, mem_idealSet_idealSmap]
      change _ ∧ x ∈ Stages.autImage K σ B ↔ _
      rw [mem_autImage_iff]
      constructor
      · rintro ⟨h1, h2⟩
        have h3 : σ.symm x ∈ Stages.idealSet Q := by rw [← htr]; exact ⟨h1, h2⟩
        have h4 := ((hQmem _).1 h3).2
        rwa [σ.apply_symm_apply] at h4
      · intro hx
        obtain ⟨z, -, hzx⟩ := id hx
        have hxB : x ∈ Stages.autImage K σ B := hzx ▸ z.2
        have hxB' : σ.symm x ∈ B := (mem_autImage_iff K σ B x).1 hxB
        have h3 : σ.symm x ∈ Stages.idealSet Q := (hQmem _).2 ⟨hxB', by rw [σ.apply_symm_apply]; exact hx⟩
        rw [← htr] at h3
        exact ⟨h3.1, hxB'⟩
    · rw [autImage_trans]; exact isEtaleOverAt_autImage K σ hEt2

variable (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem chartFieldKummerForm_of_generic_inputs' (hLF : LocalFieldComparisonAtClosedPoint K X π) (hAdj : UnitRootInCompatibleNbhd K X π) (h3 : CompatibleNbhdTransport K X π)
    (h4 : NewRootInCompatibleField K F X π) (hPt : EtaleChartPrimeLiesOverPoint' K) (hZ : SystemChartLocalIsNormalizationLocal K X π) (hCl : PointBelowClosedPointIsClosed' K X π)
    (hZB : NormalizationLocalAfterConjugateEtale' K X π) : ChartFieldKummerForm K F X π :=
  chartFieldKummerForm_of_generic_inputs K F X π hLF hAdj h3 h4 hPt hZ hCl hZB (etChartConjugateIsEtChart K)

end Foliation.AllRanks.Global.FieldCriterion
