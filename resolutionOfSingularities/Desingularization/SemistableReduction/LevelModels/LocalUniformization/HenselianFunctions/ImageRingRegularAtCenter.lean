import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.CenterSubalgebraAdjoin
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.DenseValueGroup
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.GroundFieldToricCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallDynamics
namespace Specialization
namespace PushedChart
attribute [local instance] Classical.propDecidable
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

theorem RegularityAtCenter.normValuation_eq_nnnorm (f : Ω) : normValuation Ω f = ‖f‖₊ := rfl

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem RegularityAtCenter.card_le_of_isAlgebraic {F κ : Type*} [Field F] [Field κ] [Algebra F κ] {s m : ℕ} (a : Fin s → κ)
    (b : Fin m → κ) (hb : AlgebraicIndependent F b)
    (hab : ∀ l, IsAlgebraic (IntermediateField.adjoin F (Set.range a)) (b l)) : m ≤ s := by
  classical
  have hI : (AlgebraicIndependent.matroid F κ).Indep (Set.range b) :=
    AlgebraicIndependent.matroid_indep_iff.2 hb.coe_range
  have hsub : Set.range b ⊆ (AlgebraicIndependent.matroid F κ).closure (Set.range a) := by
    rintro _ ⟨l, rfl⟩
    rw [AlgebraicIndependent.matroid_closure_eq]
    exact (IsFractionRing.isAlgebraic_iff (Algebra.adjoin F (Set.range a))
      (IntermediateField.adjoin F (Set.range a)) κ).2 (hab l)
  have h1 : (Set.range b).encard ≤ (Set.range a).encard :=
    (hI.encard_le_eRk_of_subset hsub).trans
      (((AlgebraicIndependent.matroid F κ).eRk_closure_eq _).le.trans
        ((AlgebraicIndependent.matroid F κ).eRk_le_encard _))
  have h2 : (Set.range b).encard = m := by
    rw [← Set.image_univ, hb.injective.encard_image]; simp [Set.encard_univ]
  have h3 : (Set.range a).encard ≤ s := by
    rw [← Set.image_univ]; refine (Set.encard_image_le _ _).trans ?_; simp [Set.encard_univ]
  rw [h2] at h1
  exact_mod_cast h1.trans h3

theorem RegularityAtCenter.le_of_residueSeparableOver {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    {R : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) Ω} (hR : ∀ f ∈ R, w f ≤ 1) {s : ℕ} (W : Fin s → Ω) (hW : ∀ l, W l ∈ R)
    (hSep : ResidueSeparableOver w R W) {m : ℕ} (W' : Fin m → Ω) (hW' : ∀ l, W' l ∈ R) (hind : ResiduesAlgebraicIndependent k w W') : m ≤ s := by
  obtain ⟨κ, _, _, ρ, -, hρ⟩ := Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.exists_residue_algHom (k := k) (w := w)
  have hR' : R ≤ (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.valuationSubalgebra : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) Ω) := hR
  let F : Fin s → (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.valuationSubalgebra : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) Ω) := fun l => ⟨W l, hR' (hW l)⟩
  let G : Fin m → (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.valuationSubalgebra : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) Ω) := fun l => ⟨W' l, hR' (hW' l)⟩
  have h1 := (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.residuesAlgebraicIndependent_iff ρ hρ G).mp hind
  have h2 := (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.residueSeparableOver_iff ρ hρ hR' F).mp hSep
  exact RegularityAtCenter.card_le_of_isAlgebraic (fun l => ρ (F l)) (fun l => ρ (G l)) h1
    (fun l => (h2 _ (hW' l)).isIntegral.isAlgebraic)

theorem RegularityAtCenter.eval_map_algHom {L : Type*} [CommRing L] [Algebra k L] (φ : L →ₐ[k] Ω) (q : Polynomial L) (a : L) :
    (q.map φ.toRingHom).eval (φ a) = φ (q.eval a) := by
  rw [Polynomial.eval_map]; exact Polynomial.eval₂_at_apply φ.toRingHom a

set_option maxHeartbeats 850000 in
theorem imageRingIsRegularAtCenter_of_regularAtCenterOfStandardEtale (hReg : RegularAtCenterOfStandardEtale k Ω (normValuation Ω)) (hRes : ResidueTrdegAttainedAtCenter (X := X) (Y := Y)) : ImageRingIsRegularAtCenter (X := X) (Y := Y) := by
  classical
  intro Z jm hjm hZ A₂ C₂' A₂' hC2 H₀ hGen
  obtain ⟨hB, -, hΩ, hk, -⟩ := id hZ
  have := hΩ; have := hk
  have hg : ValuationCharts.GroundFields.IsGround k Ω (normValuation Ω) := hB.ground
  have hw : HenselianValuations.IsAdmissibleBase k Ω (normValuation Ω) := Or.inr hB.ground
  have toN : ∀ {x : Ω}, normValuation Ω x < 1 → ‖x‖ < 1 := fun {x} h => by
    have h' : ‖x‖₊ < 1 := h
    exact_mod_cast h'
  have ofN : ∀ {x : Ω}, ‖x‖ < 1 → normValuation Ω x < 1 := fun {x} h => by
    show ‖x‖₊ < 1
    exact_mod_cast h
  obtain ⟨HR, hHR⟩ := hRes Z jm hjm hZ A₂ C₂' A₂' hC2 H₀ hGen
  obtain ⟨hAI, θ, G, hMon, hGc, -, hG0, hGd, hRstd⟩ := ValuationCharts.GroundFields.chartHasStandardPresentation hg _ Z.R₁
  have hBe : Z.R₁.baseAlgebra ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) {θ} = Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (insert θ (insert Z.R₁.x0 (Set.range Z.R₁.coord))) := by
    rw [Set.insert_eq θ, Algebra.adjoin_union, sup_comm]; rfl
  rw [hBe] at hRstd
  have hpre : ∀ z ∈ Z.R₁.R, ∃ f : adjoinParams (adjoinParams K ![Y.u]) Z.b, Z.Qb f = z := fun z hz =>
    AlgHom.mem_fieldRange.1 (RegularityAtCenter.mem_field_of_mem_ring Z.R₁ hz)
  have hθR : θ ∈ Z.R₁.R := by rw [hRstd]; exact le_centerSubalgebra _ (Algebra.subset_adjoin (Set.mem_insert _ _))
  have htR : ∀ i, Z.R₁.coord i ∈ Z.R₁.R := fun i => by
    rw [hRstd]
    exact le_centerSubalgebra _ (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)))
  obtain ⟨fθ, hfθ⟩ := hpre θ hθR
  obtain ⟨fx0, hfx0⟩ := hpre _ Z.R₁.x0_mem.1
  choose ft hft using fun i => hpre _ (htR i)
  let T₁ : Finset (adjoinParams (adjoinParams K ![Y.u]) Z.b) := insert fx0 (Finset.univ.image ft)
  let T₀ : Finset (adjoinParams (adjoinParams K ![Y.u]) Z.b) := insert fθ T₁
  have himg1 : ∀ φ : adjoinParams (adjoinParams K ![Y.u]) Z.b →ₐ[k] Ω,
      (fun f => φ f) '' (T₁ : Set _) = insert (φ fx0) (Set.range fun i => φ (ft i)) := by
    intro φ
    rw [Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_insert_eq, Set.image_image, Set.image_univ]
  have himg : ∀ φ : adjoinParams (adjoinParams K ![Y.u]) Z.b →ₐ[k] Ω,
      (fun f => φ f) '' (T₀ : Set _) = insert (φ fθ) (insert (φ fx0) (Set.range fun i => φ (ft i))) := by
    intro φ
    rw [Finset.coe_insert, Set.image_insert_eq, himg1 φ]
  have hQt : (fun i => Z.Qb (ft i)) = Z.R₁.coord := funext hft
  have hE : localizationAtCenterSubalgebra (normValuation Ω) (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) ((fun f => Z.Qb f) '' (H₀ : Set _))) =
      localizationAtCenterSubalgebra (normValuation Ω) (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) ((fun f => Z.Qb f) '' (T₀ : Set _))) := by
    rw [himg Z.Qb, hfθ, hfx0, hQt, ← hRstd]
    exact SetLike.coe_injective hGen.symm
  obtain ⟨D₁, hD₁, hT₁⟩ := RegularityAtCenter.exists_finset_norm_eq_imp_centerSubalgebra_le Z.Qb H₀ T₀ hE.le
  obtain ⟨D₂, hD₂, hT₂⟩ := RegularityAtCenter.exists_finset_norm_eq_imp_centerSubalgebra_le Z.Qb T₀ H₀ hE.ge
  have hcoef : ∀ n, ∃ z ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (T₁ : Set (adjoinParams (adjoinParams K ![Y.u]) Z.b)), Z.Qb z = G.coeff n := fun n =>
    exists_mem_adjoin_of_mem_adjoin_image (by rw [himg1 Z.Qb, hfx0, hQt]; exact hGc n)
  choose cf hcfA hcfQ using hcoef
  let PL : Polynomial (adjoinParams (adjoinParams K ![Y.u]) Z.b) := ∑ n ∈ Finset.range (G.natDegree + 1), Polynomial.monomial n (cf n)
  have hPLmap : PL.map Z.Qb.toRingHom = G := by
    rw [Polynomial.map_sum]
    simp only [Polynomial.map_monomial]
    conv_rhs => rw [G.as_sum_range]
    exact Finset.sum_congr rfl fun n _ => congrArg _ (hcfQ n)
  have hPLc : ∀ n, PL.coeff n ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (T₁ : Set (adjoinParams (adjoinParams K ![Y.u]) Z.b)) := by
    intro n
    rw [Polynomial.finsetSum_coeff]
    refine Subalgebra.sum_mem _ fun i _ => ?_
    rw [Polynomial.coeff_monomial_apply]; split_ifs
    · exact hcfA i
    · exact zero_mem _
  have hPLmon : PL.Monic := Polynomial.monic_of_injective Z.Qb.toRingHom.injective (by rw [hPLmap]; exact hMon)
  let dL : adjoinParams (adjoinParams K ![Y.u]) Z.b := (derivative PL).eval fθ
  have hQd : Z.Qb dL = (derivative G).eval θ := by
    rw [← hPLmap, derivative_map, ← hfθ, RegularityAtCenter.eval_map_algHom]
  have hgL : PL.eval fθ = 0 := by
    apply Z.Qb.toRingHom.injective
    change Z.Qb (PL.eval fθ) = Z.Qb 0
    rw [← RegularityAtCenter.eval_map_algHom, hPLmap, hfθ, hG0, map_zero]
  refine ⟨H₀ ∪ T₀ ∪ D₁ ∪ D₂ ∪ {dL} ∪ HR, fun c ϑ hT hK => ?_⟩
  have kp : ∀ S : Finset (adjoinParams (adjoinParams K ![Y.u]) Z.b), S ⊆ H₀ ∪ T₀ ∪ D₁ ∪ D₂ ∪ {dL} ∪ HR → PreservesNormsOn Z S ϑ :=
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
  have hB'eq : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) ((fun f => ϑ f) '' (T₀ : Set _)) = Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (insert (ϑ fθ) (insert (ϑ fx0) (Set.range (Sum.elim x' (Sum.elim y0 W0))))) := by
    rw [himg ϑ, ht']
  have hctr : localizationAtCenterSubalgebra (normValuation Ω) (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) ((fun f => ϑ f) '' (H₀ : Set _))) = localizationAtCenterSubalgebra (normValuation Ω) (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (insert (ϑ fθ) (insert (ϑ fx0) (Set.range (Sum.elim x' (Sum.elim y0 W0)))))) := by
    rw [← hB'eq]
    exact le_antisymm (hT₁ ϑ fun d hd => k1 d hd) (hT₂ ϑ fun d hd => k2 d hd)
  have hnt : ∀ i, ‖ϑ (ft i)‖ = ‖Z.R₁.coord i‖ := fun i => by
    rw [← hft i]
    exact kT _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
  have hwt : ∀ i, normValuation Ω (ϑ (ft i)) = normValuation Ω (Z.R₁.coord i) := fun i => by
    rw [RegularityAtCenter.normValuation_eq_nnnorm, RegularityAtCenter.normValuation_eq_nnnorm]; exact NNReal.eq (by simpa using hnt i)
  have hwx0 : normValuation Ω (ϑ fx0) < 1 := by
    have h1 : ‖ϑ fx0‖ = ‖Z.R₁.x0‖ := by
      rw [← hfx0]; exact kT _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    exact ofN (by rw [h1]; exact toN Z.R₁.x0_mem.2)
  obtain ⟨-, hA0le, hA0fr⟩ := isAffineModelImageGenerators Z H₀ hGen ϑ k0
  have hAff : IsAffineModel (normValuation Ω) ϑ.fieldRange (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (insert (ϑ fθ) (insert (ϑ fx0) (Set.range (Sum.elim x' (Sum.elim y0 W0)))))) := by
    refine ⟨?_, fun f hf => ?_, ?_⟩
    · rw [← hB'eq]; exact ⟨T₀.image (fun f => ϑ f), by simp⟩
    · have : f ∈ localizationAtCenterSubalgebra (normValuation Ω) (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) ((fun f => ϑ f) '' (H₀ : Set _))) := by rw [hctr]; exact le_centerSubalgebra _ hf
      exact valuation_le_one_of_mem_centerSubalgebra hA0le f this
    · rw [ValuationLeOneSubalgebra.forall_mem_iff_exists_div_iff_adjoin_eq, ← RegularityAtCenter.adjoin_centerSubalgebra_eq_adjoin, ← hctr, RegularityAtCenter.adjoin_centerSubalgebra_eq_adjoin]
      exact ValuationLeOneSubalgebra.forall_mem_iff_exists_div_iff_adjoin_eq.1 hA0fr
  have hAI' : AlgebraicIndependent k (Sum.elim x' (Sum.elim y0 W0)) := by
    rw [ht']
    rw [← hQt] at hAI
    exact (AlgebraicIndependent.of_comp Z.Qb hAI).map' ϑ.toRingHom.injective
  have hprodL : fx0 * ∏ i, ft (Sum.inl i) = algebraMap k (adjoinParams (adjoinParams K ![Y.u]) Z.b) Z.R₁.π := by
    apply Z.Qb.toRingHom.injective
    change Z.Qb (fx0 * ∏ i, ft (Sum.inl i)) = Z.Qb (algebraMap k _ Z.R₁.π)
    rw [map_mul, map_prod, hfx0, AlgHom.commutes]
    simp only [hft]
    exact Z.R₁.prod_eq
  have hprod : ϑ fx0 * ∏ i, x' i = algebraMap k Ω Z.R₁.π := by
    show ϑ fx0 * ∏ i, ϑ (ft (Sum.inl i)) = _
    rw [← map_prod, ← map_mul, hprodL, AlgHom.commutes]
  have hGc' : ∀ n, (PL.map ϑ.toRingHom).coeff n ∈
      Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (insert (ϑ fx0) (Set.range (Sum.elim x' (Sum.elim y0 W0)))) := by
    intro n
    rw [Polynomial.coeff_map, ht', ← himg1 ϑ]
    exact map_mem_adjoin_image ϑ (hPLc n)
  have hG0' : (PL.map ϑ.toRingHom).eval (ϑ fθ) = 0 := by
    rw [RegularityAtCenter.eval_map_algHom, hgL, map_zero]
  have hGd' : normValuation Ω ((derivative (PL.map ϑ.toRingHom)).eval (ϑ fθ)) = 1 := by
    rw [derivative_map, RegularityAtCenter.eval_map_algHom]
    have h1 : normValuation Ω (ϑ dL) = normValuation Ω (Z.Qb dL) := by
      rw [RegularityAtCenter.normValuation_eq_nnnorm, RegularityAtCenter.normValuation_eq_nnnorm]; exact NNReal.eq (by simpa using kd dL (Finset.mem_singleton_self _))
    show normValuation Ω (ϑ dL) = 1
    rw [h1, hQd]; exact hGd
  have hx : ∀ i, normValuation Ω (x' i) < 1 := fun i => by
    show normValuation Ω (ϑ (ft (Sum.inl i))) < 1; rw [hwt]; exact (Z.R₁.x_mem i).2
  have hy : ∀ j, normValuation Ω (y0 j) < 1 := fun j => by
    show normValuation Ω (ϑ (ft (Sum.inr (Sum.inl j)))) < 1; rw [hwt]; exact (Z.R₁.y_mem j).2
  obtain ⟨c', s', y', W', hcs, hy', hW'c, hW'i, hW'sep, hgen⟩ :=
    hReg ϑ.fieldRange Z.R₁.r Z.R₁.c Z.R₁.s Z.R₁.π (ϑ fx0) x' y0 W0 (ϑ fθ) (PL.map ϑ.toRingHom) hAff hAI'
      Z.R₁.pi_ne Z.R₁.pi_lt hprod (hPLmon.map _) hGc' hG0' hGd' hwx0 hx hy
  have hxc : ∀ i, x' i ∈ localizationAtCenterSubalgebra (normValuation Ω) (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (insert (ϑ fθ) (insert (ϑ fx0) (Set.range (Sum.elim x' (Sum.elim y0 W0)))))) := fun i =>
    le_centerSubalgebra _ (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨Sum.inl i, rfl⟩)))
  have hx0c : ϑ fx0 ∈ localizationAtCenterSubalgebra (normValuation Ω) (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (insert (ϑ fθ) (insert (ϑ fx0) (Set.range (Sum.elim x' (Sum.elim y0 W0)))))) :=
    le_centerSubalgebra _ (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  obtain ⟨m, Wm, hWm, hWmi, hm⟩ := hHR c ϑ hT kR
  have hms : m ≤ s' := RegularityAtCenter.le_of_residueSeparableOver (valuation_le_one_of_mem_centerSubalgebra hAff.2.1) W' hW'c hW'sep Wm (fun l => hctr ▸ hWm l) hWmi
  have hsub : ∀ f ∈ localizationAtCenterSubalgebra (normValuation Ω) (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (insert (ϑ fθ) (insert (ϑ fx0) (Set.range (Sum.elim x' (Sum.elim y0 W0)))))), f ∈ ϑ.fieldRange := by
    rintro _ ⟨g, hg, h, hh, -, rfl⟩; exact (hAff.2.2 _).2 ⟨g, hg, h, hh, rfl⟩
  have hsr : s' ≤ residueTrdeg k (restrictValuation (normValuation Ω) ϑ.fieldRange) :=
    Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.le_residueTrdeg hw (HenselianValuations.HenselizationAndKrasner.abhyankarInequality hw) hAff.essFiniteType (fun l => hsub _ (hW'c l)) hW'i
  have hxw : ∀ i, normValuation Ω (x' i) = normValuation Ω (Z.R₁.x i) := fun i => hwt (Sum.inl i)
  have hcard : ((Z.R₁.r + c' + s' : ℕ) : Cardinal.{u}) = Algebra.trdeg k ϑ.fieldRange := by
    have e1 : Z.R₁.r + c' + s' = Z.R₁.r + Z.R₁.c + Z.R₁.s := by omega
    let eQ : adjoinParams (adjoinParams K ![Y.u]) Z.b ≃ₐ[k] Z.Qb.fieldRange := AlgEquiv.ofInjectiveField Z.Qb
    let eϑ : adjoinParams (adjoinParams K ![Y.u]) Z.b ≃ₐ[k] ϑ.fieldRange := AlgEquiv.ofInjectiveField ϑ
    rw [e1, Z.R₁.dim_eq, ← eQ.trdeg_eq, eϑ.trdeg_eq]
  rw [hctr]
  refine ⟨Z.R₁.π, ϑ fx0, x', c', s', y', W', fun i => ⟨ft (Sum.inl i), hft _, rfl⟩,
    ⟨fun i h0 => ?_, fun e γ hγ he => ?_⟩, Z.R₁.pi_ne, toN Z.R₁.pi_lt, hprod, hx0c, toN hwx0,
    fun i => ⟨hxc i, toN (hx i)⟩, fun j => ⟨(hy' j).1, toN (hy' j).2⟩, hW'c,
    fun f hf h1 => hgen f hf (ofN h1), hW'i, le_antisymm hsr (hm ▸ hms), hcard⟩
  · apply Z.R₁.valIndep.1 i
    have := hxw i
    rw [h0, map_zero] at this
    exact (Valuation.zero_iff _).1 this.symm
  · apply Z.R₁.valIndep.2 e γ hγ
    simpa only [hxw] using he

theorem imageRingIsRegularAtCenter_of_residueTrdegAttained (hReg : RegularAtCenterOfStandardEtale k Ω (normValuation Ω)) (hRes : ResidueTrdegAttainedAtCenter (X := X) (Y := Y)) : ImageRingIsRegularAtCenter (X := X) (Y := Y) :=
  imageRingIsRegularAtCenter_of_regularAtCenterOfStandardEtale hReg hRes

end PushedChart
end Specialization
end BallDynamics
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
