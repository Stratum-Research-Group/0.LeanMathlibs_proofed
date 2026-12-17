import Foliation.AllRanks.Local.Slicing.BaseEssFiniteType
import Foliation.AllRanks.Local.Slicing.LogFoliationEssEtaleBaseChange
import Foliation.AllRanks.Local.Slicing.EnlargementDerivationChartLayer
import Foliation.Algebra.EssentiallyEtaleBasic

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Slicing

section Gen

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem derivation_mapsTo_of_isLocalIndEtaleOver_of_mapsTo_into {S T : Subalgebra k E} (hST : IsLocalIndEtaleOver S T) {θ : Derivation k E E}
    (hθ : ∀ s ∈ S, θ s ∈ T) : ∀ t ∈ T, θ t ∈ T := by
  obtain ⟨h, hie⟩ := hST
  letI : Algebra S T := (Subalgebra.inclusion h).toRingHom.toAlgebra
  let N : Submodule T E := LinearMap.range (Algebra.linearMap T E)
  have hN : ∀ x : E, x ∈ N ↔ x ∈ T := fun x => by
    constructor
    · rintro ⟨t, rfl⟩; exact t.2
    · intro hx; exact ⟨⟨x, hx⟩, rfl⟩
  haveI : IsScalarTower S T E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hsmul : ∀ (t : T) (x : E), t • (Submodule.Quotient.mk x : E ⧸ N) = Submodule.Quotient.mk ((t : E) * x) :=
    fun t x => by rw [← Submodule.Quotient.mk_smul]; rfl
  have hsmulS : ∀ (s : S) (x : E), s • (Submodule.Quotient.mk x : E ⧸ N) = Submodule.Quotient.mk ((s : E) * x) :=
    fun s x => by rw [← Submodule.Quotient.mk_smul]; rfl
  let Dq : Derivation S T (E ⧸ N) :=
    { toFun := fun t => Submodule.Quotient.mk (θ (t : E))
      map_add' := fun a b => by
        show Submodule.Quotient.mk (θ ((a : E) + (b : E))) =
          Submodule.Quotient.mk (θ (a : E)) + Submodule.Quotient.mk (θ (b : E))
        rw [map_add, Submodule.Quotient.mk_add]
      map_smul' := fun s t => by
        have e1 : ((s • t : T) : E) = (s : E) * (t : E) := by
          first
            | rfl
            | (rw [Algebra.smul_def]; rfl)
            | (rw [Subalgebra.coe_smul, Algebra.smul_def]; rfl)
            | simp [Algebra.smul_def]
        show Submodule.Quotient.mk (θ ((s • t : T) : E)) = s • Submodule.Quotient.mk (θ (t : E))
        rw [e1, Derivation.leibniz, smul_eq_mul, smul_eq_mul, Submodule.Quotient.mk_add]
        have h0 : (Submodule.Quotient.mk ((t : E) * θ s) : E ⧸ N) = 0 := by
          rw [Submodule.Quotient.mk_eq_zero, hN]
          exact T.mul_mem t.2 (hθ s s.2)
        rw [h0, add_zero, hsmulS]
      map_one_eq_zero' := by
        show Submodule.Quotient.mk (θ ((1 : T) : E)) = 0
        rw [OneMemClass.coe_one, Derivation.map_one_eq_zero, Submodule.Quotient.mk_zero]
      leibniz' := fun a b => by
        show Submodule.Quotient.mk (θ ((a : E) * (b : E))) =
          a • Submodule.Quotient.mk (θ (b : E)) + b • Submodule.Quotient.mk (θ (a : E))
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, Submodule.Quotient.mk_add, hsmul, hsmul] }
  have hD := GoodLocus.derivation_eq_zero_of_localIndEtale hie Dq
  intro t ht
  have h0 : Dq ⟨t, ht⟩ = 0 := by rw [hD]; rfl
  have h1 : (Submodule.Quotient.mk (θ t) : E ⧸ N) = 0 := h0
  rw [Submodule.Quotient.mk_eq_zero, hN] at h1
  exact h1

end Gen

section Inst

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]
variable {D : UniformizationData k Ω E} (P : SliceChoices D)

theorem exists_eq_sum_smul_foliationLogDerivations_of_mem_chartFoliationLogDerivations {n ρ : ℕ} (hP : P.IsAdmissible n ρ) : ∀ θ ∈ P.chartFoliationLogDerivations, ∃ (m : ℕ) (a : Fin m → E) (θs : Fin m → Derivation k E E),
    (∀ i, a i ∈ P.chart.R ∧ θs i ∈ P.foliationLogDerivations) ∧ θ = ∑ i, a i • θs i := by
  classical
  intro θ hθ
  set S := scaledBoundaryNormalization P.chart P.boundaryScale with hSdef
  have hSR : S ≤ P.chart.R := fun z hz => scaledBoundaryNormalization_le_R P hP hz
  have hind : IsLocalIndEtaleOver S P.chart.R := hP.2.2.2.1.2.2.1
  haveI : Algebra.IsAlgebraic D.K E := hP.1.satisfiesConditionsWithoutDensity.isAlgebraic
  have hAS : ∀ a ∈ D.A, a ∈ S := fun a ha => mem_scaledBoundaryNormalization_of_mem_chartIntersectBase P (mem_chartIntersectBase_of_mem_A P hP ha)
  have hfrac : ∀ x ∈ D.K, ∃ a ∈ S, ∃ b ∈ S, b ≠ 0 ∧ x = a / b := fun x hx => by
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hP.1.satisfiesConditionsWithoutDensity.K_eq_fractions x hx
    exact ⟨a, hAS a ha, b, hAS b hb, hb0, rfl⟩

  obtain ⟨σ, hσ⟩ := (Algebra.essFiniteType_iff k S).1 (scaledBoundaryNormalization_essFiniteType P hP)
  let g : Fin σ.card → S := fun l => (σ.equivFin.symm l : S)
  have hrg : Set.range g = (σ : Set S) := by
    ext z
    constructor
    · rintro ⟨l, rfl⟩; exact (σ.equivFin.symm l).2
    · intro hz; exact ⟨σ.equivFin ⟨z, hz⟩, by simp [g]⟩
  rw [← hrg] at hσ

  let eb := Fintype.equivFin (Fin P.chart.r ⊕ Fin D.numBoundary)
  let xz : Fin (Fintype.card (Fin P.chart.r ⊕ Fin D.numBoundary)) → E := fun i => scaledBoundary P.chart P.boundaryScale (eb.symm i)
  have hlamS : ∀ η, IsLogDerivationOver S xz η ↔ IsLogDerivation S (scaledBoundary P.chart P.boundaryScale) η := fun η => by
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun b => ?_⟩
      have := h2 (eb b)
      simpa [xz] using this
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun i => h2 _⟩
  let co := logCoordinates (k := k) (fun l => ((g l : S) : E)) xz
  have hΛ : ∀ η, IsLogDerivationOver S xz η ↔ ∀ n, co η n ∈ S := fun η =>
    isLogDerivationOver_iff_logCoordinates le_rfl g hσ xz (fun i => zs_mem_scaledBoundaryNormalization P hP _) η id
  have hΛ' : ∀ η, IsLogDerivationOver P.chart.R xz η ↔ ∀ n, co η n ∈ P.chart.R := fun η =>
    isLogDerivationOver_iff_logCoordinates hSR g hσ xz (fun i => zs_mem_R P hP _) η (derivation_mapsTo_of_isLocalIndEtaleOver_of_mapsTo_into hind)
  have hzero : ∀ η : Derivation k E E, co η = 0 → η = 0 := by
    intro η h0
    have hg0 : ∀ l, η ((g l : S) : E) = 0 := fun l => by
      have := congrFun h0 (Fin.castAdd _ l); rwa [logCoordinates_castAdd] at this
    have hS0 : ∀ s ∈ S, η s = 0 := by
      intro s hs
      exact derivation_eq_zero_of_localization_generators (A := S) (Set.range g) hσ (η.compAlgebraMap S)
        (by rintro _ ⟨l, rfl⟩; exact hg0 l) ⟨s, hs⟩
    exact derivation_eq_zero_of_vanish_on_subalgebra D.K S hfrac η hS0

  let L : Subfield E := Subfield.closure (S : Set E)
  have hOL : ∀ z ∈ S, z ∈ L := fun z hz => Subfield.subset_closure hz
  have hL : ∀ z ∈ L, ∃ a ∈ S, ∃ b ∈ S, b ≠ 0 ∧ z = a / b := by
    intro z hz
    obtain ⟨y, hy, w, hw, rfl⟩ := Subfield.mem_closure_iff.1 hz
    have hcl : Subring.closure (S : Set E) = S.toSubring := Subring.closure_eq S.toSubring
    rw [hcl] at hy hw
    by_cases hw0 : w = 0
    · exact ⟨0, S.zero_mem, 1, S.one_mem, one_ne_zero, by rw [hw0, div_zero, zero_div]⟩
    · exact ⟨y, hy, w, hw, hw0, rfl⟩
  have hKL : ∀ a ∈ D.K, a ∈ L := by
    intro a ha
    obtain ⟨p, hp, q, hq, hq0, rfl⟩ := hP.1.satisfiesConditionsWithoutDensity.K_eq_fractions a ha
    exact L.div_mem (hOL _ (hAS p hp)) (hOL _ (hAS q hq))
  have hFEL : ∀ η : Derivation k E E, (∃ Dd ∈ D.F, ∀ a : D.K, η (a : E) = ((Dd a : D.K) : E)) →
      ∀ n, co η n ∈ L := by
    rintro η ⟨Dd, -, hη⟩
    have hηK : ∀ a ∈ D.K, η a ∈ L := fun a ha => by rw [hη ⟨a, ha⟩]; exact hKL _ (Dd ⟨a, ha⟩).2
    have hval : ∀ z ∈ S, η z ∈ L := fun z hz =>
      derivation_mem_subfield_of_isIntegral D.K L hKL η hηK (hOL z hz) (Algebra.IsAlgebraic.isAlgebraic (R := D.K) z).isIntegral
    intro n
    refine Fin.addCases (fun l => ?_) (fun i => ?_) n
    · rw [logCoordinates_castAdd]; exact hval _ (g l).2
    · rw [logCoordinates_natAdd]
      exact L.mul_mem (L.inv_mem (hOL _ (zs_mem_scaledBoundaryNormalization P hP _))) (hval _ (zs_mem_scaledBoundaryNormalization P hP _))

  have hθR : ∀ t ∈ P.chart.R, θ t ∈ P.chart.R := hθ.2.1
  have hθΛ : IsLogDerivationOver P.chart.R xz θ := by
    refine ⟨hθR, fun i => ?_⟩
    set b := eb.symm i
    obtain ⟨w, hw, hwe⟩ := hθ.2.2 b
    have hepU := isUnitIn_ep P.chart hP.1.isOfRationalType.2.1 hP.2.2.1 hP.2.2.2.1.1 b
    have hepR : P.boundaryScale b ∈ P.chart.R := hP.2.2.2.1.1 b
    refine ⟨w + θ (P.boundaryScale b) * (P.boundaryScale b)⁻¹, add_mem hw (mul_mem (hθR _ hepR) hepU.2.2), ?_⟩
    have hzs : scaledBoundary P.chart P.boundaryScale b = P.boundaryScale b * chartBoundary P.chart b := rfl
    show θ (scaledBoundary P.chart P.boundaryScale b) = scaledBoundary P.chart P.boundaryScale b * _
    have hl := θ.leibniz (P.boundaryScale b) (chartBoundary P.chart b)
    rw [← hzs, hwe, smul_eq_mul, smul_eq_mul] at hl
    rw [hl, hzs]
    have hep0 := hepU.2.1
    field_simp
  have hco := (hΛ' θ).1 hθΛ
  let Vco : Submodule E (Fin _ → E) := (extendedFoliation D.K D.F).map co
  have hV : ∀ v ∈ Vco, v ∈ Submodule.span E {w | w ∈ Vco ∧ ∀ j, w j ∈ L} := by
    intro v hv
    obtain ⟨η, hη, rfl⟩ := hv
    have hηs : η ∈ Submodule.span E {η | ∃ Dd ∈ D.F, ∀ a : D.K, η (a : E) = ((Dd a : D.K) : E)} := hη
    have : co η ∈ (Submodule.span E {η | ∃ Dd ∈ D.F, ∀ a : D.K, η (a : E) = ((Dd a : D.K) : E)}).map co :=
      Submodule.mem_map_of_mem hηs
    rw [Submodule.map_span] at this
    refine (Submodule.span_mono ?_) this
    rintro _ ⟨ζ, hζ, rfl⟩
    exact ⟨Submodule.mem_map_of_mem (Submodule.subset_span hζ), hFEL ζ hζ⟩
  have hflat : @Module.Flat S P.chart.R _ _ (Subalgebra.inclusion hSR).toRingHom.toAlgebra.toModule := by
    obtain ⟨h', hie⟩ := hind
    letI : Algebra S P.chart.R := (Subalgebra.inclusion h').toRingHom.toAlgebra
    exact Algebra.flat_of_localIndEtale hie
  obtain ⟨m, y, w, hyR, hw, hsum⟩ := subspace_inf_lattice_flat_baseChange S P.chart.R hSR hflat L hOL hL Vco hV (co θ)
    (Submodule.mem_map_of_mem hθ.1) hco
  choose ζ hζ hζco using fun l => (hw l).1
  have hζΛ : ∀ l, IsLogDerivationOver S xz (ζ l) := fun l => (hΛ (ζ l)).2 (by rw [hζco]; exact (hw l).2)
  refine ⟨m, y, ζ, fun l => ⟨hyR l, hζ l, (hlamS (ζ l)).1 (hζΛ l)⟩, ?_⟩
  have h0 : co (θ - ∑ l, y l • ζ l) = 0 := by
    rw [map_sub, map_sum]
    simp only [map_smul]
    rw [hsum]
    simp only [hζco, sub_self]
  exact sub_eq_zero.1 (hzero _ h0)

end Inst

end Foliation.AllRanks.Local.Slicing
