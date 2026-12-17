import Foliation.Curves.Local.Uniformization.ChartLocalizationEssEtale
import Foliation.Curves.Local.Derivations.HenselizationLocalIndEtale
import Foliation.Algebra.EssentiallyEtaleTransStatement

universe u

namespace Foliation.Curves.Local.Uniformization

open Derivations Algebra

section Generic

variable {P Q H : Type u} [CommRing P] [CommRing Q] [CommRing H]

theorem localIndEtale_comp (hComp : EssentiallyEtaleTrans.{u}) [Algebra P Q] [Algebra Q H] [Algebra P H]
    [IsScalarTower P Q H] (hPQ : EssentiallyEtale P Q) (hlPQ : IsLocalHom (algebraMap P Q))
    (hQH : LocalIndEtale Q H) : LocalIndEtale P H := by
  obtain ⟨hl, ι, Rα, hdir, hcov, hR⟩ := hQH
  let e : ∀ i, Rα i ≃ₐ[P] (Rα i).restrictScalars P := fun i =>
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  refine ⟨?_, ι, fun i => (Rα i).restrictScalars P, ?_, hcov, fun i => ⟨?_, ?_⟩⟩
  · rw [IsScalarTower.algebraMap_eq P Q H]
    exact RingHom.isLocalHom_comp _ _
  · exact hdir.mono_comp _ fun _ _ h => h
  · refine ⟨fun x hx => ?_⟩
    have h1 : IsUnit ((e i).symm x) := (hR i).1.map_nonunit _ hx
    have h2 := h1.map (e i)
    rwa [AlgEquiv.apply_symm_apply] at h2
  · have h1 : EssentiallyEtale P (Rα i) := hComp P Q (Rα i) hPQ (hR i).2
    exact essentiallyEtale_of_algEquiv h1 (e i)

theorem localIndEtale_of_algEquiv {A B : Type u} [CommRing A] [CommRing B] [Algebra P A] [Algebra P B]
    (h : LocalIndEtale P A) (e : A ≃ₐ[P] B) : LocalIndEtale P B := by
  obtain ⟨hl, ι, Rα, hdir, hcov, hR⟩ := h
  refine ⟨?_, ι, fun i => (Rα i).map e.toAlgHom, ?_, fun r => ?_, fun i => ⟨?_, ?_⟩⟩
  · have : algebraMap P B = (e : A →+* B).comp (algebraMap P A) := by
      ext x; simp
    rw [this]
    exact RingHom.isLocalHom_comp _ _
  · exact hdir.mono_comp _ fun _ _ h => Subalgebra.map_mono h
  · obtain ⟨i, hi⟩ := hcov (e.symm r)
    exact ⟨i, ⟨e.symm r, hi, by simp⟩⟩
  · refine ⟨fun x hx => ?_⟩
    obtain ⟨y, hy, hyx⟩ := x.2
    have hu : IsUnit (e.symm (x : B)) := hx.map e.symm
    have hy' : (e.symm (x : B)) = y := by rw [← hyx]; simp
    rw [hy'] at hu
    have hu2 : IsUnit (⟨y, hy⟩ : Rα i) := (hR i).1.map_nonunit _ hu
    have := hu2.map (e.subalgebraMap (Rα i)).toRingEquiv.toRingHom
    convert this using 1
    apply Subtype.ext
    rw [← hyx]
    rfl
  · exact essentiallyEtale_of_algEquiv (hR i).2 (e.subalgebraMap (Rα i))

end Generic

section Chain

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]

theorem localIndEtale_of_le_of_le (hComp : EssentiallyEtaleTrans.{u}) {P Q H : Subalgebra k Ω} (h1 : P ≤ Q)
    (h2 : Q ≤ H)
    (hess : @EssentiallyEtale P Q _ _ (Subalgebra.inclusion h1).toRingHom.toAlgebra)
    (hl : @IsLocalHom P Q _ _ _ _ (@algebraMap P Q _ _ (Subalgebra.inclusion h1).toRingHom.toAlgebra))
    (hind : @LocalIndEtale Q H _ _ (Subalgebra.inclusion h2).toRingHom.toAlgebra)
    (R' : Subalgebra P Ω) (hR' : (R' : Set Ω) = H) : LocalIndEtale P R' := by
  letI iPQ : Algebra P Q := (Subalgebra.inclusion h1).toRingHom.toAlgebra
  letI iQH : Algebra Q H := (Subalgebra.inclusion h2).toRingHom.toAlgebra
  letI iPH : Algebra P H := ((algebraMap Q H).comp (algebraMap P Q)).toAlgebra
  have : IsScalarTower P Q H := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hPH : LocalIndEtale P H := localIndEtale_comp hComp hess hl hind
  have hmem : ∀ x : Ω, x ∈ H ↔ x ∈ R' := fun x => by
    rw [← SetLike.mem_coe, ← hR', SetLike.mem_coe]
  let e : H ≃ₐ[P] R' :=
    { toFun := fun x => ⟨x, (hmem x).1 x.2⟩
      invFun := fun x => ⟨x, (hmem x).2 x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  exact localIndEtale_of_algEquiv hPH e

end Chain

section Concrete

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

theorem chartLocalRing_le_R (hC7 : ChartRingsRegularHenselisation K F) (hT : T.IsBlockTower F) {c : TowerChart F T} (hc : c.IsTowerChart) :
    chartLocalRing c ≤ c.stageRing T.numBlocks := by
  have hH : IsDominatedHenselianSubring (c.stageRing T.numBlocks) := ((hC7 T hT c hc).2 T.numBlocks le_rfl).2.1
  rintro _ ⟨a, ha, s, hs, hs1, rfl⟩
  have hs' := chartResiduePolyRing_le_R hC7 hT hc (chartPolyRing_le_chartResiduePolyRing hc hs)
  rw [div_eq_mul_inv]
  exact mul_mem (chartResiduePolyRing_le_R hC7 hT hc (chartPolyRing_le_chartResiduePolyRing hc ha)) (hH.1.2 s hs' hs1)

noncomputable def chartRingOverLocalRing (hC7 : ChartRingsRegularHenselisation K F) (hT : T.IsBlockTower F) {c : TowerChart F T} (hc : c.IsTowerChart) :
    Subalgebra (chartLocalRing c) Ω :=
  { (c.stageRing T.numBlocks).toSubsemiring with
    algebraMap_mem' := fun p => chartLocalRing_le_R hC7 hT hc p.2 }

theorem coe_chartRingOverLocalRing (hC7 : ChartRingsRegularHenselisation K F) (hT : T.IsBlockTower F) {c : TowerChart F T} (hc : c.IsTowerChart) :
    (chartRingOverLocalRing hC7 hT hc : Set Ω) = c.stageRing T.numBlocks := rfl

theorem R_localIndEtale (hE29 : UnramifiedOverNormalIsEssentiallyEtale.{u}) (hComp : EssentiallyEtaleTrans.{u}) (hstd : IsStandardFramedSetup K F)
    (hL1 : MonomialExpansionFacts K F) (hC7 : ChartRingsRegularHenselisation K F) (hT : T.IsBlockTower F) {c : TowerChart F T} (hc : c.IsTowerChart)
    [IsRegularLocalRing (chartLocalRing c)] [IsIntegrallyClosed (chartLocalRing c)] :
    LocalIndEtale (chartLocalRing c) (chartRingOverLocalRing hC7 hT hc) := by
  have hA1 : ∀ s ∈ chartResiduePolyRing c, ‖s‖ ≤ 1 := norm_le_one_of_mem_chartResiduePolyRing hC7 hT hc
  have hA0 : ∀ s ∈ chartPolyRing c, ‖s‖ ≤ 1 := fun s hs => hA1 s (chartPolyRing_le_chartResiduePolyRing hc hs)
  have : IsIntegrallyClosed (chartResiduePolyRing c) := isIntegrallyClosed_chartResiduePolyRing hstd hL1 hT hc
  obtain ⟨hle, hind⟩ := henselizationIn_localIndEtale_over_localizationAtContraction K hstd.1 (chartResiduePolyRing c) hA1 this
  have hess := essentiallyEtale_localizationAtContraction_chartResiduePolyRing hE29 hstd hC7 hT hc
  have hl := isLocalHom_inclusion_of_isDominatedLocalSubring (chartLocalRing_le_localizationAtContraction hc) (isDominatedLocalSubring_localizationAtContraction hA0) (isDominatedLocalSubring_localizationAtContraction hA1)
  refine localIndEtale_of_le_of_le hComp (chartLocalRing_le_localizationAtContraction hc) hle hess hl hind (chartRingOverLocalRing hC7 hT hc) ?_
  rw [coe_chartRingOverLocalRing, R_eq_henselizationIn_chartResiduePolyRing hC7 hT hc]

end Concrete

end Foliation.Curves.Local.Uniformization
