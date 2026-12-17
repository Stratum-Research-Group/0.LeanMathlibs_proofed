import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.BoundaryCharts.HomogeneousPresentation
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.HomogeneousAwayCharts

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation DirectSum

universe u

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {p : ℕ} {j : ℕ} {F : EquivariantBoundaryVariety k K j} {V : PointSpace k K}
  {R : Subalgebra k K}

noncomputable def map (D : GradedChartAt p F V R) {S'' : Type u} [CommRing S''] (ι : D.c.S →+* S'')
    (he : ι.FormallyEtale) (hf : ι.EssFiniteType) (A'' : Subalgebra k K) (hch : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A'')
    (hsp : spec A'' ⊆ spec D.c.A) (hmem : R ∈ spec A'') (hinv : F.G.IsHomogeneous A'') (σ'' : S'' →+* A'')
    (hsurj : Function.Surjective σ'') (hker : RingHom.ker σ'' = Ideal.span {ι (D.c.C.equation p)})
    (hσι : ∀ s, ((σ'' (ι s) : A'') : K) = ((D.c.σ s : D.c.A) : K))
    (𝒜'' : (Fin j → ℤ) → AddSubgroup S'') (gr : GradedRing 𝒜'') (hι : ∀ l x, x ∈ D.𝒜 l → ι x ∈ 𝒜'' l)
    (hσ'' : ∀ l s, s ∈ 𝒜'' l → ((σ'' s : A'') : K) ∈ F.G.pc l) : GradedChartAt p F V R where
  c := { n := D.c.n, S := S'', C := mapLogChart D.c.C ι he hf, A := A'', chart := hch,
         sub := fun _ h => D.c.sub (hsp h), σ := σ'', surj := hsurj,
         ker := by rw [mapLogChart_equation]; exact hker,
         pi := fun R' hR' => by
           rw [D.c.pi R' (hsp hR')]
           congr 2
           have e : (∏ i, (mapLogChart D.c.C ι he hf).coord i ^ (mapLogChart D.c.C ι he hf).α i) =
               ι (∏ i, D.c.C.coord i ^ D.c.C.α i) := by
             rw [map_prod]; exact Finset.prod_congr rfl (fun i _ => by rw [map_pow, mapLogChart_coord]; rfl)
           rw [e, hσι] }
  mem := hmem
  inv := hinv
  𝒜 := 𝒜''
  grA := gr
  wt := D.wt
  hwt := fun i => hι _ _ (D.hwt i)
  hFF0 := by have := hι _ _ D.hFF0; rw [← mapLogChart_equation D.c.C ι he hf] at this; exact this
  hσ := hσ''
  xsR := fun i hi => by
    show ((σ'' ((mapLogChart D.c.C ι he hf).coord i) : A'') : K) ∈ nonUnitsIn R
    rw [mapLogChart_coord, hσι]; exact D.xsR i hi

section
variable (D : GradedChartAt p F V R) {S'' : Type u} [CommRing S''] (ι : D.c.S →+* S'')
    (he : ι.FormallyEtale) (hf : ι.EssFiniteType) (A'' : Subalgebra k K) (hch : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A'')
    (hsp : spec A'' ⊆ spec D.c.A) (hmem : R ∈ spec A'') (hinv : F.G.IsHomogeneous A'') (σ'' : S'' →+* A'')
    (hsurj : Function.Surjective σ'') (hker : RingHom.ker σ'' = Ideal.span {ι (D.c.C.equation p)})
    (hσι : ∀ s, ((σ'' (ι s) : A'') : K) = ((D.c.σ s : D.c.A) : K))
    (𝒜'' : (Fin j → ℤ) → AddSubgroup S'') (gr : GradedRing 𝒜'') (hι : ∀ l x, x ∈ D.𝒜 l → ι x ∈ 𝒜'' l)
    (hσ'' : ∀ l s, s ∈ 𝒜'' l → ((σ'' s : A'') : K) ∈ F.G.pc l)

theorem map_coord (i : Fin D.c.n) :
    (map D ι he hf A'' hch hsp hmem hinv σ'' hsurj hker hσι 𝒜'' gr hι hσ'').c.C.coord i = ι (D.c.C.coord i) := rfl

end

noncomputable def homogeneousAway (D : GradedChartAt p F V R) (h : D.c.S) {d : Fin j → ℤ} (hh : h ∈ D.𝒜 d)
    (hu : IsUnitIn R ((D.c.σ h : D.c.A) : K)) : GradedChartAt p F V R :=
  letI := D.grA
  map D (algebraMap D.c.S (Localization.Away h)) (formallyEtale_algebraMap_localizationAway h) (essFiniteType_algebraMap_localizationAway h)
    (adjoinInv D.c.A ((D.c.σ h : D.c.A) : K)) (isNormalAffineChart_adjoinInv_and_spec_eq D.c.chart (D.c.σ h).2 hu.2.1).1
    (by rw [(isNormalAffineChart_adjoinInv_and_spec_eq D.c.chart (D.c.σ h).2 hu.2.1).2]; exact fun _ h => h.1)
    (by rw [(isNormalAffineChart_adjoinInv_and_spec_eq D.c.chart (D.c.σ h).2 hu.2.1).2]; exact ⟨D.mem, hu⟩)
    (isHomogeneous_adjoinInv F.G D.inv (D.c.σ h).2 (D.hσ _ _ hh) hu.2.1)
    (localizationAwayLift D.c.σ h hu.2.1) (localizationAwayLift_surjective _ _ _ D.c.surj) (ker_localizationAwayLift _ _ _ _ D.c.ker) (localizationAwayLift_algebraMap _ _ _)
    (awayGrading D.𝒜 hh) (gradedRingAway hh) (fun _ _ hx => algebraMap_mem_awayGrading hh hx)
    (by
      intro l s hs
      obtain ⟨n, a, ha, e⟩ := (mem_awayGrading_iff hh).1 hs
      have e2 := congrArg (fun y => ((localizationAwayLift D.c.σ h hu.2.1 y : adjoinInv D.c.A _) : K)) e
      simp only [map_mul, MulMemClass.coe_mul, localizationAwayLift_algebraMap] at e2
      have hn : ((D.c.σ (h ^ n) : D.c.A) : K) ≠ 0 := by
        rw [map_pow, SubmonoidClass.coe_pow]; exact pow_ne_zero _ hu.2.1
      have e3 : ((localizationAwayLift D.c.σ h hu.2.1 s : adjoinInv D.c.A _) : K) =
          ((D.c.σ a : D.c.A) : K) * ((D.c.σ (h ^ n) : D.c.A) : K)⁻¹ := by
        rw [← e2, mul_assoc, mul_inv_cancel₀ hn, mul_one]
      rw [e3]
      have := F.G.mul _ _ _ _ (D.hσ _ _ ha) (F.G.inv _ _ (D.hσ _ _ (SetLike.pow_mem_graded n hh)))
      rwa [add_neg_cancel_right] at this)

section
variable (D : GradedChartAt p F V R) (h : D.c.S) {d : Fin j → ℤ} (hh : h ∈ D.𝒜 d)
    (hu : IsUnitIn R ((D.c.σ h : D.c.A) : K))

theorem homogeneousAway_coord (i : Fin D.c.n) :
    (homogeneousAway D h hh hu).c.C.coord i = algebraMap D.c.S (Localization.Away h) (D.c.C.coord i) := rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.HomogeneousAwayCharts
