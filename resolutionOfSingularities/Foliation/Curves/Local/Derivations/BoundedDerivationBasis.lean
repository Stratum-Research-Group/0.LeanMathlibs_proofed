import Foliation.Curves.Local.Derivations.BasisFieldExpansion
import Foliation.Curves.Local.Derivations.BoundedDerivationsThickTower
import Foliation.Curves.Local.Derivations.BoundedDerivationExtension
import Foliation.Curves.Local.Derivations.DenseMaximalThickTower
import Foliation.Curves.Local.Derivations.MaximalThickTowers

universe u

namespace Foliation.Curves.Local.Derivations
open Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω] {K : IntermediateField k Ω}
  {F : MonomialFrame K} {T : BlockTower Ω}

noncomputable def derivationCoeff (c : TowerChart F T) (θ0 : Derivation k (T.stageField F T.numBlocks) Ω)
    (e : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) : Ω :=
  if e.isLeft then θ0 (coordInTopField c e) / c.coord e else θ0 (coordInTopField c e)

theorem derivation_eq_sum_derivationCoeff (h : IsStandardFramedSetup K F) (h10 : ChartDerivationLatticeBasis K F) (hT : T.IsBlockTower F) {c : TowerChart F T}
    (hc : c.IsTowerChart) (θ0 : Derivation k (T.stageField F T.numBlocks) Ω) (a : T.stageField F T.numBlocks) :
    θ0 a = ∑ e, derivationCoeff c θ0 e * ((c.basisDerivation e a : T.stageField F T.numBlocks) : Ω) := by
  classical
  have := h.1.1
  let D' : Derivation k (T.stageField F T.numBlocks) Ω :=
    θ0 - ∑ e, (mulLeftLinearMap (T.stageField F T.numBlocks) (derivationCoeff c θ0 e)).compDer (c.basisDerivation e)
  have hD'app : ∀ a, D' a = θ0 a - ∑ e, derivationCoeff c θ0 e * ((c.basisDerivation e a : T.stageField F T.numBlocks) : Ω) := by
    intro a
    simp only [D', Derivation.sub_apply, derivation_finset_sum_apply]
    rfl
  have hkill : ∀ e', D' (coordInTopField c e') = 0 := by
    intro e'
    rw [hD'app]
    simp only [basisDerivation_coordInTopField h h10 hT hc]
    have : ∀ e, derivationCoeff c θ0 e *
        ((if e = e' then (if e.isLeft then coordInTopField c e else 1) else 0 : T.stageField F T.numBlocks) : Ω)
        = if e = e' then derivationCoeff c θ0 e * ((if e.isLeft then coordInTopField c e else 1 : T.stageField F T.numBlocks) : Ω)
          else 0 := by
      intro e; split_ifs <;> simp
    simp only [this, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rcases e' with i | j | p
    · simp only [derivationCoeff, Sum.isLeft_inl, if_true]
      rw [coe_coordInTopField (c := c) (e := .inl i) (xp_mem_L_top h.2 hc i)]
      change θ0 _ - θ0 _ / c.monomial i * c.monomial i = 0
      rw [div_mul_cancel₀ _ (base_xp_ne_zero h.2 hc.isBaseChart i), sub_self]
    · simp [derivationCoeff]
    · simp [derivationCoeff]
  have hmemk : ∀ e', c.coord e' ∈ derivationKernelField D' := by
    intro e'
    have := mem_derivationKernelField_of_apply_eq_zero (D := D') (hkill e')
    rwa [coe_coordInTopField (coord_mem_L_top h hT hc e')] at this
  have hall := L_le_derivationKernelField_of_charZero (M := Ω) h.2 hc D' T.numBlocks (fun i => hmemk (.inl i))
    (fun j => hmemk (.inr (.inl j))) (fun p _ => hmemk (.inr (.inr p))) T.numBlocks le_rfl
  have := apply_eq_zero_of_mem_derivationKernelField (D := D') (a := a) (hall a.2)
  rw [hD'app] at this
  exact sub_eq_zero.1 this

theorem exists_isTowerChart_of_isThick (hD8 : ExistsChartSmallEtaWithRequirements K F) (hT : T.IsBlockTower F) (hth : T.IsThick F) :
    ∃ c : TowerChart F T, c.IsTowerChart := by
  obtain ⟨c0, hc0, -, -⟩ := hD8 T hT hth 1 one_pos (fun _ _ => ∅) (fun _ _ => ∅)
    (fun _ _ => ∅) (fun _ _ => ∅)
    (fun j => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩)
    (by intro j d; simp) (by intro j d; simp) (by intro j d; simp) (by intro j d; simp)
  exact ⟨c0, hc0⟩

theorem existsUnique_boundedExtension_of_isMaximalThick (h : IsStandardFramedSetup K F) (hK5 : Algebra.KurschakCompletionAlgClosed.{u}) (h14 : ChartDerivationsMonomialAndBounded K F)
    (hT : T.IsMaximalThick F) :
    (∀ θ0 : Derivation k (T.stageField F T.numBlocks) Ω, ∃! θ : Derivation k Ω Ω, θ ∈ boundedDerivations k Ω ∧
      ∀ a : T.stageField F T.numBlocks, θ a = θ0 a) ∧
    ∀ θ ∈ boundedDerivations k Ω, derivationOrder θ = derivationOrderOn (T.stageField F T.numBlocks) (fun a => θ a) := by
  haveI := h.1.2.1; haveI := h.1.2.2.completeSpace
  exact existsUnique_boundedExtension_of_dense (T.stageField F T.numBlocks) (dense_field_of_isMaximalThick h hK5 hT) (h14.2.2 T hT.1 hT.2.1)

theorem exists_boundedBasisDerivations (h : IsStandardFramedSetup K F) (hK5 : Algebra.KurschakCompletionAlgClosed.{u}) (h14 : ChartDerivationsMonomialAndBounded K F)
    (h10 : ChartDerivationLatticeBasis K F) (hT : T.IsMaximalThick F) {c : TowerChart F T} (hc : c.IsTowerChart) :
    ∃ E : (Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) → Derivation k Ω Ω, (∀ e, E e ∈ boundedDerivations k Ω) ∧
      (∀ e (a : T.stageField F T.numBlocks), E e a = ((c.basisDerivation e a : T.stageField F T.numBlocks) : Ω)) ∧
      ∀ θ ∈ boundedDerivations k Ω, θ = ∑ e, derivationCoeff c (θ.compAlgebraMap (T.stageField F T.numBlocks)) e • E e := by
  haveI := h.1.2.1; haveI := h.1.2.2.completeSpace
  have hdense := dense_field_of_isMaximalThick h hK5 hT
  have hiii := existsUnique_boundedExtension_of_isMaximalThick h hK5 h14 hT
  let θ0 : (Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) → Derivation k (T.stageField F T.numBlocks) Ω := fun e =>
    (Algebra.linearMap (T.stageField F T.numBlocks) Ω).compDer (c.basisDerivation e)
  choose E hE using fun e => (hiii.1 (θ0 e)).exists
  have hEa : ∀ e (a : T.stageField F T.numBlocks), E e a = ((c.basisDerivation e a : T.stageField F T.numBlocks) : Ω) := fun e a => by
    rw [(hE e).2 a]; rfl
  refine ⟨E, fun e => (hE e).1, hEa, fun θ hθ => ?_⟩
  have hσ : (∑ e, derivationCoeff c (θ.compAlgebraMap (T.stageField F T.numBlocks)) e • E e) ∈ boundedDerivations k Ω :=
    Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _ (hE e).1
  refine boundedDerivation_eq_of_eqOn_dense (T.stageField F T.numBlocks) hdense ((mem_boundedDerivations_iff θ).1 hθ) ((mem_boundedDerivations_iff _).1 hσ)
    fun a => ?_
  rw [derivation_finset_sum_apply]
  simp only [Derivation.smul_apply, smul_eq_mul, hEa]
  have := derivation_eq_sum_derivationCoeff h h10 hT.1 hc (θ.compAlgebraMap (T.stageField F T.numBlocks)) a
  rw [Derivation.compAlgebraMap_apply] at this
  exact this

theorem sum_smul_boundedBasis_apply_coord (h : IsStandardFramedSetup K F) (h10 : ChartDerivationLatticeBasis K F) (hT : T.IsBlockTower F) {c : TowerChart F T}
    (hc : c.IsTowerChart) (E : (Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) → Derivation k Ω Ω)
    (hEa : ∀ e (a : T.stageField F T.numBlocks), E e a = ((c.basisDerivation e a : T.stageField F T.numBlocks) : Ω))
    (g : (Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) → Ω) (e' : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) :
    (∑ e, g e • E e) (c.coord e') = g e' * (if e'.isLeft then c.coord e' else 1) := by
  classical
  rw [derivation_finset_sum_apply, ← coe_coordInTopField (coord_mem_L_top h hT hc e')]
  simp only [Derivation.smul_apply, smul_eq_mul, hEa, basisDerivation_coordInTopField h h10 hT hc]
  have : ∀ e, g e * ((if e = e' then (if e.isLeft then coordInTopField c e else 1) else 0 : T.stageField F T.numBlocks) : Ω)
      = if e = e' then g e * ((if e.isLeft then coordInTopField c e else 1 : T.stageField F T.numBlocks) : Ω) else 0 := by
    intro e; split_ifs <;> simp
  simp only [this, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  split_ifs <;> simp

theorem eq_zero_of_mul_coordFactor_eq_zero (h : IsStandardFramedSetup K F) {c : TowerChart F T} (hc : c.IsTowerChart) {g : Ω}
    (e' : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) (hg : g * (if e'.isLeft then c.coord e' else 1) = 0) :
    g = 0 := by
  rcases e' with i | j | p
  · simp only [Sum.isLeft_inl, if_true] at hg
    exact (mul_eq_zero.1 hg).resolve_right (base_xp_ne_zero h.2 hc.isBaseChart i)
  · simpa using hg
  · simpa using hg

theorem finrank_boundedDerivations_eq (h : IsStandardFramedSetup K F) (hK5 : Algebra.KurschakCompletionAlgClosed.{u}) (h14 : ChartDerivationsMonomialAndBounded K F)
    (hD8 : ExistsChartSmallEtaWithRequirements K F) (h10 : ChartDerivationLatticeBasis K F) (hT : T.IsMaximalThick F) :
    FiniteDimensional Ω (boundedDerivations k Ω) ∧ Module.finrank Ω (boundedDerivations k Ω) = F.valueRank + F.residueTrdeg + T.numElems := by
  classical
  obtain ⟨c, hc⟩ := exists_isTowerChart_of_isThick hD8 hT.1 hT.2.1
  obtain ⟨E, hED, hEa, hexp⟩ := exists_boundedBasisDerivations h hK5 h14 h10 hT hc
  let v : (Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) → boundedDerivations k Ω := fun e => ⟨E e, hED e⟩
  have hli : LinearIndependent Ω v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg e'
    have h1 : (∑ e, g e • E e) = 0 := by
      have := congrArg Subtype.val hg
      simpa [v, Submodule.coe_sum] using this
    have h2 := sum_smul_boundedBasis_apply_coord h h10 hT.1 hc E hEa g e'
    rw [h1, Derivation.zero_apply] at h2
    exact eq_zero_of_mul_coordFactor_eq_zero h hc e' h2.symm
  have hsp : ⊤ ≤ Submodule.span Ω (Set.range v) := by
    rintro x -
    have hx : x = ∑ e, derivationCoeff c ((x : Derivation k Ω Ω).compAlgebraMap (T.stageField F T.numBlocks)) e • v e := by
      apply Subtype.ext
      simp only [v, Submodule.coe_sum, Submodule.coe_smul]
      exact hexp x x.2
    rw [hx]
    exact Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨e, rfl⟩)
  let b := Module.Basis.mk hli hsp
  refine ⟨Module.Finite.of_basis b, ?_⟩
  rw [Module.finrank_eq_card_basis b]
  simp [Fintype.card_sum, BlockTower.numElems, add_assoc]

end Foliation.Curves.Local.Derivations
