import Desingularization.SemistableReduction.StableCharts.CenterSubalgebraAdjoin
import Desingularization.SemistableReduction.StableCharts.DenseValueGroup
import Desingularization.SemistableReduction.ChartsOfValuations.TrivialOnBaseCharts
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace TowerExtensions
namespace Specialization
namespace RationalRankCharts
attribute [local instance] Classical.propDecidable
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem CenterSubalgebraNormValuation.normValuation_eq_nnnorm (f : Ω) : normValuation Ω f = ‖f‖₊ := rfl

set_option maxHeartbeats 850000 in
theorem existsRegularParameters_of_regularAtCenterOfStandardEtale (hReg : ExistsRegularParametersOfStandardEtaleAdjoin k Ω (normValuation Ω)) (hRes : ExistsAlgebraicIndependentResiduesEqResidueTrdeg (X := X) (Y := Y)) : ExistsRegularParameters (X := X) (Y := Y) := by
  classical
  intro Z jm hjm hZ A₂ C₂' A₂' hC2 H₀ hGen
  obtain ⟨hB, -, hΩ, hk, -⟩ := id hZ
  have := hΩ; have := hk
  have hw : ImmediateExtensions.IsTrivialOnBase k Ω (normValuation Ω) := NormValuation.isTrivialOnBase_of_largeField hB
  obtain ⟨HR, hHR⟩ := hRes Z jm hjm hZ A₂ C₂' A₂' hC2 H₀ hGen
  obtain ⟨hAI, θ, G, hMon, -, hG0, hGd, hRstd⟩ := Charts.TrivialOnBase.chartHasMonicStandardPresentation_of_isTrivialOnBase hw _ Z.R₁
  have hpre : ∀ z ∈ Z.R₁.R, ∃ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, Z.Qb f = z := fun z hz =>
    AlgHom.mem_fieldRange.1 (CenterSubalgebraNormValuation.mem_field_of_mem_localRing Z.R₁ hz)
  have hθR : θ ∈ Z.R₁.R := by rw [hRstd]; exact le_localizationAtCenterSubalgebra _ (Algebra.subset_adjoin (Set.mem_insert _ _))
  have htR : ∀ i, Z.R₁.coordinates i ∈ Z.R₁.R := fun i => by
    rw [hRstd]; exact le_localizationAtCenterSubalgebra _ (Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
  obtain ⟨fθ, hfθ⟩ := hpre θ hθR
  choose ft hft using fun i => hpre _ (htR i)
  let T₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b) := insert fθ (Finset.univ.image ft)
  have himg : ∀ φ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω,
      (fun f => φ f) '' (T₀ : Set _) = insert (φ fθ) (Set.range fun i => φ (ft i)) := by
    intro φ
    rw [Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_insert_eq, Set.image_image, Set.image_univ]
  have hQt : (fun i => Z.Qb (ft i)) = Z.R₁.coordinates := funext hft
  have hE : localizationAtCenterSubalgebra (normValuation Ω) (Algebra.adjoin k ((fun f => Z.Qb f) '' (H₀ : Set _))) =
      localizationAtCenterSubalgebra (normValuation Ω) (Algebra.adjoin k ((fun f => Z.Qb f) '' (T₀ : Set _))) := by
    rw [himg Z.Qb, hfθ, hQt, ← hRstd]
    exact SetLike.coe_injective hGen.symm
  obtain ⟨D₁, hD₁, hT₁⟩ := CenterSubalgebraNormValuation.exists_finset_centerSubalgebra_le_of_norm_eq Z.Qb H₀ T₀ hE.le
  obtain ⟨D₂, hD₂, hT₂⟩ := CenterSubalgebraNormValuation.exists_finset_centerSubalgebra_le_of_norm_eq Z.Qb T₀ H₀ hE.ge
  let dL : adjoinTuple (adjoinTuple K ![Y.u]) Z.b := ((derivative G).map (MvPolynomial.aeval ft).toRingHom).eval fθ
  let gL : adjoinTuple (adjoinTuple K ![Y.u]) Z.b := (G.map (MvPolynomial.aeval ft).toRingHom).eval fθ
  have hQd : Z.Qb dL = (derivative (G.map (MvPolynomial.aeval Z.R₁.coordinates).toRingHom)).eval θ := by
    simp only [dL]; rw [CenterSubalgebraNormValuation.map_eval_map_aeval, hQt, hfθ, derivative_map]
  have hgL : gL = 0 := by
    apply Z.Qb.toRingHom.injective
    change Z.Qb gL = Z.Qb 0
    simp only [gL]; rw [CenterSubalgebraNormValuation.map_eval_map_aeval, hQt, hfθ, hG0, map_zero]
  refine ⟨H₀ ∪ T₀ ∪ D₁ ∪ D₂ ∪ {dL} ∪ HR, fun c ϑ hT hK => ?_⟩
  have kp : ∀ S : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b), S ⊆ H₀ ∪ T₀ ∪ D₁ ∪ D₂ ∪ {dL} ∪ HR → PreservesNorms Z S ϑ :=
    fun S hS h hh => hK h (hS hh)
  have k0 := kp H₀ (by intro x hx; simp [hx])
  have kT := kp T₀ (by intro x hx; simp [hx])
  have k1 := kp D₁ (by intro x hx; simp [hx])
  have k2 := kp D₂ (by intro x hx; simp [hx])
  have kd := kp {dL} (by intro x hx; simp at hx; simp [hx])
  have kR := kp HR (by intro x hx; simp [hx])
  let x' : Fin Z.R₁.r → Ω := fun i => ϑ (ft (Sum.inl i))
  let y0 : Fin Z.R₁.c → Ω := fun j => ϑ (ft (Sum.inr (Sum.inl j)))
  let W0 : Fin Z.R₁.s → Ω := fun l => ϑ (ft (Sum.inr (Sum.inr l)))
  have ht' : Sum.elim x' (Sum.elim y0 W0) = fun i => ϑ (ft i) := by
    funext i; rcases i with i | i | i <;> rfl
  have hB'eq : Algebra.adjoin k ((fun f => ϑ f) '' (T₀ : Set _)) =
      Algebra.adjoin k (insert (ϑ fθ) (Set.range (Sum.elim x' (Sum.elim y0 W0)))) := by
    rw [himg ϑ, ht']
  have hctr : localizationAtCenterSubalgebra (normValuation Ω) (Algebra.adjoin k ((fun f => ϑ f) '' (H₀ : Set _))) =
      localizationAtCenterSubalgebra (normValuation Ω) (Algebra.adjoin k (insert (ϑ fθ) (Set.range (Sum.elim x' (Sum.elim y0 W0))))) := by
    rw [← hB'eq]
    exact le_antisymm (hT₁ ϑ fun d hd => k1 d hd) (hT₂ ϑ fun d hd => k2 d hd)
  have hnt : ∀ i, ‖ϑ (ft i)‖ = ‖Z.R₁.coordinates i‖ := fun i => by
    rw [← hft i]; exact kT _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  have hwt : ∀ i, normValuation Ω (ϑ (ft i)) = normValuation Ω (Z.R₁.coordinates i) := fun i => by
    rw [CenterSubalgebraNormValuation.normValuation_eq_nnnorm, CenterSubalgebraNormValuation.normValuation_eq_nnnorm]; exact NNReal.eq (by simpa using hnt i)
  obtain ⟨-, hA0le, hA0fr⟩ := isAffineModelAdjoinImageOfPreservesNorms Z H₀ hGen ϑ k0
  have hAff : IsAffineModel (normValuation Ω) ϑ.fieldRange
      (Algebra.adjoin k (insert (ϑ fθ) (Set.range (Sum.elim x' (Sum.elim y0 W0))))) := by
    refine ⟨?_, fun f hf => ?_, ?_⟩
    · rw [← hB'eq]; exact ⟨T₀.image (fun f => ϑ f), by simp⟩
    · have : f ∈ localizationAtCenterSubalgebra (normValuation Ω) (Algebra.adjoin k ((fun f => ϑ f) '' (H₀ : Set _))) := by rw [hctr]; exact le_localizationAtCenterSubalgebra _ hf
      exact valuation_le_one_of_mem_localizationAtCenterSubalgebra hA0le f this
    · rw [IntegerSubalgebra.mem_iff_exists_div_iff_adjoin_eq, ← CenterSubalgebraNormValuation.adjoin_centerSubalgebra, ← hctr, CenterSubalgebraNormValuation.adjoin_centerSubalgebra]
      exact IntegerSubalgebra.mem_iff_exists_div_iff_adjoin_eq.1 hA0fr
  have hAI' : AlgebraicIndependent k (Sum.elim x' (Sum.elim y0 W0)) := by
    rw [ht']
    rw [← hQt] at hAI
    exact (AlgebraicIndependent.of_comp Z.Qb hAI).map' ϑ.toRingHom.injective
  have hG0' : (G.map (MvPolynomial.aeval (Sum.elim x' (Sum.elim y0 W0))).toRingHom).eval (ϑ fθ) = 0 := by
    rw [ht', ← CenterSubalgebraNormValuation.map_eval_map_aeval]; exact (show ϑ gL = 0 by rw [hgL, map_zero])
  have hGd' : normValuation Ω ((derivative (G.map (MvPolynomial.aeval (Sum.elim x' (Sum.elim y0 W0))).toRingHom)).eval
      (ϑ fθ)) = 1 := by
    rw [ht', derivative_map, ← CenterSubalgebraNormValuation.map_eval_map_aeval]
    have h1 : normValuation Ω (ϑ dL) = normValuation Ω (Z.Qb dL) := by
      rw [CenterSubalgebraNormValuation.normValuation_eq_nnnorm, CenterSubalgebraNormValuation.normValuation_eq_nnnorm]; exact NNReal.eq (by simpa using kd dL (Finset.mem_singleton_self _))
    rw [h1, hQd]; exact hGd
  have hx : ∀ i, normValuation Ω (x' i) < 1 := fun i => by
    show normValuation Ω (ϑ (ft (Sum.inl i))) < 1; rw [hwt]; exact (Z.R₁.x_mem i).2
  have hy : ∀ j, normValuation Ω (y0 j) < 1 := fun j => by
    show normValuation Ω (ϑ (ft (Sum.inr (Sum.inl j)))) < 1; rw [hwt]; exact (Z.R₁.y_mem j).2
  obtain ⟨c', y', hy', hgen, hdim⟩ :=
    hReg ϑ.fieldRange Z.R₁.r Z.R₁.c Z.R₁.s x' y0 W0 (ϑ fθ) G hAff hAI' hMon hG0' hGd' hx hy
  have hxc : ∀ i, x' i ∈ localizationAtCenterSubalgebra (normValuation Ω) (Algebra.adjoin k (insert (ϑ fθ) (Set.range (Sum.elim x' (Sum.elim y0 W0))))) :=
    fun i => le_localizationAtCenterSubalgebra _ (Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨Sum.inl i, rfl⟩))
  obtain ⟨s'', W'', hWc, hWi, hWs, hWmax⟩ := Charts.TrivialOnBase.existsSeparatingResidueBasis_of_isTrivialOnBase hw _ hAff.1 hAff.2.1
  have hdim' : ringKrullDim (localizationAtCenterSubalgebra (normValuation Ω) (Algebra.adjoin k (insert (ϑ fθ) (Set.range (Sum.elim x' (Sum.elim y0 W0)))))) =
      Fintype.card (Fin Z.R₁.r ⊕ Fin c') := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; exact hdim
  obtain ⟨-, hcard⟩ := Charts.TrivialOnBase.trdegEqOfRegularParameters_of_isTrivialOnBase hw ϑ.fieldRange _ hAff (Fin Z.R₁.r ⊕ Fin c') (Sum.elim x' y') s'' W''
    (fun i => by rcases i with i | j; exacts [⟨hxc i, hx i⟩, hy' j]) hWc hWi hgen hWs hdim'
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hcard
  obtain ⟨m, Wm, hWm, hWmi, hm⟩ := hHR c ϑ hT kR
  have hms : m ≤ s'' := hWmax m Wm (fun l => hctr ▸ hWm l) hWmi
  have hsub : ∀ f ∈ localizationAtCenterSubalgebra (normValuation Ω) (Algebra.adjoin k (insert (ϑ fθ) (Set.range (Sum.elim x' (Sum.elim y0 W0))))),
      f ∈ ϑ.fieldRange := by
    rintro _ ⟨g, hg, h, hh, -, rfl⟩; exact (hAff.2.2 _).2 ⟨g, hg, h, hh, rfl⟩
  have hsr : s'' ≤ Desingularization.residueTrdeg k (Desingularization.restrict (normValuation Ω) ϑ.fieldRange) :=
    Desingularization.SemistableReduction.LocalMonomialization.le_resTrdeg_of_resIndep hw (ImmediateExtensions.HenselizationPropositions.abhyankarInequality hw) hAff.essFiniteType (fun l => hsub _ (hWc l)) hWi
  have hxw : ∀ i, normValuation Ω (x' i) = normValuation Ω (Z.R₁.x i) := fun i => hwt (Sum.inl i)
  rw [hctr]
  refine ⟨x', c', s'', y', W'', fun i => ⟨ft (Sum.inl i), hft _, rfl⟩, ⟨fun i h0 => ?_, fun e he => ?_⟩,
    fun i => ⟨hxc i, hx i⟩, hy', hWc, hgen, hWi, le_antisymm hsr (hm ▸ hms), hcard⟩
  · apply Z.R₁.valIndep.1 i
    have := hxw i
    rw [h0, map_zero] at this
    exact (Valuation.zero_iff _).1 this.symm
  · apply Z.R₁.valIndep.2 e
    simpa only [hxw] using he

theorem existsRegularParameters_of_existsResidueIndependentAtCenter (hReg : ExistsRegularParametersOfStandardEtaleAdjoin k Ω (normValuation Ω)) (hRes : ExistsAlgebraicIndependentResiduesEqResidueTrdeg (X := X) (Y := Y)) : ExistsRegularParameters (X := X) (Y := Y) :=
  existsRegularParameters_of_regularAtCenterOfStandardEtale hReg hRes

end RationalRankCharts
end Specialization
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
