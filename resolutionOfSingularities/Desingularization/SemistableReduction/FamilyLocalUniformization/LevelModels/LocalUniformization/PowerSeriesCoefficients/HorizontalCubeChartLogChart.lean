import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.PowerSeriesCoefficients.HorizontalCubeChart
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.LaurentMonomialIndependence
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.EtalenessOverLogCoordinates
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.LogCharts
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.laurentMonomial_map (i : K →ₐ[k] K') {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) :
    Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (fun j => Units.map (i : K →* K') (e j)) a = i (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial e a) := by
  unfold Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial
  simp only [← map_zpow, ← map_prod, Units.coe_map]
  rfl

theorem _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.monomialTerm_map (i : K →ₐ[k] K') {r : ℕ} (e : Fin r → Kˣ) (q : k × (Fin r → ℤ)) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm (fun j => Units.map (i : K →* K') (e j)) q = i (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q) := by
  rw [Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.monomialTerm_eq, Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.monomialTerm_eq, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.laurentMonomial_map, map_mul, AlgHom.commutes]

def _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.exponentBase {c d : ℕ} (m : ℕ) (α : (Fin c ⊕ Fin (d + m)) →₀ ℕ) : (Fin c ⊕ Fin d) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => α (Sum.map id (Fin.castAdd m) j)

def _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.exponentVars (c : ℕ) {d m : ℕ} (α : (Fin c ⊕ Fin (d + m)) →₀ ℕ) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun b => α (Sum.inr (Fin.natAdd d b))

theorem _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.ext_of_exponentBase_exponentVars {c d m : ℕ} {α β : (Fin c ⊕ Fin (d + m)) →₀ ℕ} (h1 : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.exponentBase m α = Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.exponentBase m β) (h2 : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.exponentVars c α = Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.exponentVars c β) : α = β := by
  ext j
  rcases j with j | j
  · exact DFunLike.congr_fun h1 (Sum.inl j)
  · refine Fin.addCases (fun l => ?_) (fun b => ?_) j
    · exact DFunLike.congr_fun h1 (Sum.inr l)
    · exact DFunLike.congr_fun h2 b

theorem _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.prod_pow_sumElim_append (i : K →ₐ[k] K') {c d m : ℕ} (y : Fin c → K) (W : Fin d → K) (v : Fin m → K') (α : (Fin c ⊕ Fin (d + m)) →₀ ℕ) :
    (α.prod fun j n => Sum.elim (i ∘ y) (Fin.append (i ∘ W) v) j ^ n) =
      i ((Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.exponentBase m α).prod fun j n => Sum.elim y W j ^ n) * (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.exponentVars c α).prod fun b n => v b ^ n := by
  rw [Finsupp.prod_fintype α _ (fun _ => pow_zero _), Finsupp.prod_fintype (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.exponentBase m α) _ (fun _ => pow_zero _),
    Finsupp.prod_fintype (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.exponentVars c α) _ (fun _ => pow_zero _), Fintype.prod_sum_type, Fintype.prod_sum_type, Fin.prod_univ_add,
    map_mul, map_prod, map_prod, mul_assoc]
  simp only [Sum.elim_inl, Sum.elim_inr, Fin.append_left, Fin.append_right, Function.comp_apply, map_pow, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.exponentBase, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.exponentVars,
    Finsupp.coe_equivFunOnFinite_symm, Sum.map_inl, Sum.map_inr, id_eq]

theorem _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.logMonomialsLinearIndependent_append_vars (i : K →ₐ[k] K') {m : ℕ} (v : Fin m → K') (hv : AlgebraicIndependent i.fieldRange v) {r c d : ℕ} (e : Fin r → Kˣ)
    (Q Q' : Set (k × (Fin r → ℤ))) (y : Fin c → K) (W : Fin d → K) (h : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogMonomialsLinearIndependent (k := k) e Q y W) :
    Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogMonomialsLinearIndependent (k := k) (fun j => Units.map (i : K →* K') (e j)) Q' (i ∘ y) (Fin.append (i ∘ W) v) := by
  classical
  set f0 : (Fin r → ℤ) × ((Fin c ⊕ Fin d) →₀ ℕ) → K :=
    fun t => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial e t.1 * t.2.prod fun j n => Sum.elim y W j ^ n with hf0
  let b : (Fin r → ℤ) × ((Fin c ⊕ Fin d) →₀ ℕ) → i.fieldRange := fun t => ⟨i (f0 t), AlgHom.mem_fieldRange.2 ⟨_, rfl⟩⟩
  have hb : LinearIndependent k b := by
    apply LinearIndependent.of_comp (IntermediateField.val i.fieldRange).toLinearMap
    exact h.map' i.toLinearMap (LinearMap.ker_eq_bot.2 i.toRingHom.injective)
  have hbc := linearIndependent_smul hb (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.linearIndependent_monomials i v hv)
  let E : (Fin r → ℤ) × ((Fin c ⊕ Fin (d + m)) →₀ ℕ) → ((Fin r → ℤ) × ((Fin c ⊕ Fin d) →₀ ℕ)) × (Fin m →₀ ℕ) := fun t =>
    ((t.1, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.exponentBase m t.2), Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.exponentVars c t.2)
  have hE : Function.Injective E := by
    rintro ⟨q, α⟩ ⟨q', α'⟩ hqq
    simp only [E, Prod.mk.injEq] at hqq
    obtain ⟨⟨h1, h2⟩, h3⟩ := hqq
    exact Prod.ext h1 (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.ext_of_exponentBase_exponentVars h2 h3)
  unfold Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogMonomialsLinearIndependent
  convert hbc.comp E hE using 1
  funext ⟨q, α⟩
  simp only [Function.comp_apply, E, b, hf0]
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.laurentMonomial_map, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.prod_pow_sumElim_append]
  show _ = i (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial e q * (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.exponentBase m α).prod fun j n => Sum.elim y W j ^ n) * _
  rw [map_mul, mul_assoc]
end

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.isEtaleInclusion_trans {P A B : Subalgebra vk.integer K} (h1 : P ≤ A) (h2 : A ≤ B) (e1 : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsEtaleInclusion P A h1) (e2 : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsEtaleInclusion A B h2) :
    Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsEtaleInclusion P B (h1.trans h2) := by
  show RingHom.Etale (Subalgebra.inclusion (h1.trans h2)).toRingHom
  exact RingHom.Etale.stableUnderComposition (Subalgebra.inclusion h1).toRingHom (Subalgebra.inclusion h2).toRingHom e1 e2

theorem _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.isEtaleInclusion_away (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) {A : Subalgebra vk.integer K} {f : K} (hf : f ∈ A) (h0 : f ≠ 0) :
    Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsEtaleInclusion A (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A f) (fun _ hx => Algebra.subset_adjoin (Or.inl hx)) := by
  letI : Algebra A (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A f) := (Subalgebra.inclusion (show A ≤ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A f from fun _ hx => Algebra.subset_adjoin (Or.inl hx))).toRingHom.toAlgebra
  have : IsLocalization.Away (⟨f, hf⟩ : A) (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A f) := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints.isLocalization_away hB (⟨f, hf⟩ : A) h0
  exact Algebra.Etale.of_isLocalizationAway (⟨f, hf⟩ : A)

theorem _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.monoidTermAlgebra_append_eq_adjoinVars (i : K →ₐ[k] K') {m : ℕ} (v : Fin m → K') {r c d : ℕ} (e : Fin r → Kˣ) (Q : Set (k × (Fin r → ℤ)))
    (y : Fin c → K) (W : Fin d → K) :
    Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.monoidTermAlgebra (vk := vk) (fun j => Units.map (i : K →* K') (e j)) Q (i ∘ y) (Fin.append (i ∘ W) v) = Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.adjoinVars i (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.monoidTermAlgebra (vk := vk) e Q y W) v := by
  have hmem : ∀ z ∈ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.monoidTermAlgebra (vk := vk) e Q y W, i z ∈ Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.adjoinVars i (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.monoidTermAlgebra (vk := vk) e Q y W) v :=
    fun z hz => Algebra.subset_adjoin (Or.inl ⟨z, hz, rfl⟩)
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro x ((⟨q, hq, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩)
    · rw [SetLike.mem_coe, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.monomialTerm_map]
      exact hmem _ (Algebra.subset_adjoin (Or.inl (Or.inl ⟨q, hq, rfl⟩)))
    · exact hmem _ (Algebra.subset_adjoin (Or.inl (Or.inr ⟨j, rfl⟩)))
    · refine Fin.addCases (fun l => ?_) (fun b => ?_) j
      · rw [Fin.append_left]; exact hmem _ (Algebra.subset_adjoin (Or.inr ⟨l, rfl⟩))
      · rw [Fin.append_right]; exact Algebra.subset_adjoin (Or.inr ⟨b, rfl⟩)
  · apply Algebra.adjoin_le
    rintro x (hx | ⟨b, rfl⟩)
    · have hle : (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.monoidTermAlgebra (vk := vk) e Q y W).map (i.restrictScalars vk.integer) ≤
          Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.monoidTermAlgebra (vk := vk) (fun j => Units.map (i : K →* K') (e j)) Q (i ∘ y) (Fin.append (i ∘ W) v) := by
        rw [Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.monoidTermAlgebra, AlgHom.map_adjoin]
        apply Algebra.adjoin_le
        rintro _ ⟨w, hw, rfl⟩
        rcases hw with ((⟨a, ha, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩)
        · exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨a, ha, (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.monomialTerm_map i e a).symm⟩))
        · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨j, rfl⟩))
        · exact Algebra.subset_adjoin (Or.inr ⟨Fin.castAdd m j, by rw [Fin.append_left]; rfl⟩)
      exact hle hx
    · exact Algebra.subset_adjoin (Or.inr ⟨Fin.natAdd d b, by rw [Fin.append_right]⟩)

theorem _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.isLogChart_horizontalCubeChart (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) (i : K →ₐ[k] K') {m : ℕ} (v : Fin m → K') (hv : AlgebraicIndependent i.fieldRange v)
    (hgen : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤) {π₀ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf vk K} {A1 : Subalgebra vk.integer K} {r c d : ℕ}
    (hr : r = 0) {e : Fin r → Kˣ} {y : Fin c → K} {W : Fin d → K} {a₀ : k × (Fin r → ℤ)} (h : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsLogChart π₀ A1 e Set.univ y W a₀)
    (π' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf vk K') (hrad : ∀ T ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.horizontalCubeChart i A1 v), Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical T (π' T) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical T {Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm (fun j => Units.map (i : K →* K') (e j)) a₀}) :
    Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsLogChart π' (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.horizontalCubeChart i A1 v) (fun j => Units.map (i : K →* K') (e j)) Set.univ (i ∘ y) (Fin.append (i ∘ W) v) a₀ := by
  obtain ⟨hch, -, ⟨hPA, hEt⟩, hInd, -, ha₀, -, -⟩ := h
  have hv0 : ∀ b, v b ≠ 0 := fun b => hv.ne_zero b
  refine ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.isAffineChart_horizontalCubeChart hB i hch v hv hgen, ⟨0, Fin.elim0, fun _ => hr, (Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.polytopeMonoid_eq_univ_of_fin_zero _).symm⟩, ?_,
    Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.logMonomialsLinearIndependent_append_vars i v hv e _ _ y W hInd, trivial, ha₀, fun _ _ _ => ⟨0, trivial⟩, hrad⟩
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.monoidTermAlgebra_append_eq_adjoinVars, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.horizontalCubeChart_eq_away i A1 v hv0]
  obtain ⟨h1, e1⟩ := Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.isEtaleInclusion_adjoinVars i v hv hPA hEt
  exact ⟨_, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.isEtaleInclusion_trans h1 _ e1 (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.isEtaleInclusion_away hB (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.prod_mem_adjoinVars i A1 v) (Finset.prod_ne_zero_iff.2 fun b _ => hv0 b))⟩
end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood
