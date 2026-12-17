import Foliation.AllRanks.Global.Stages.TangentChartCombinationInputs
import Foliation.AllRanks.Global.Stages.InitialStageSystem
import Foliation.AllRanks.Global.Stages.DerivationLiftInitialSystem

noncomputable section

namespace Foliation.AllRanks.Global.Stages.DerivationLift

open Compat.Torification Resolution
open Statement.RationalCharts

universe u

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

section Gen

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem derivation_eq_sum_presentation {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] {ρ n : ℕ}
    (δ : Fin ρ → IntDerivation A) (D0 : Fin (ρ + n) → IntDerivation (MvPolynomial (Fin n) A))
    (hact : IsPresentationAction δ D0) (b : Fin n → B) (jB : B →+* E) (θ : Derivation k E E) (e : Fin ρ → E)
    (he : ∀ x : A, θ (jB (algebraMap A B x)) = ∑ a, e a * jB (algebraMap A B (δ a x))) :
    ∀ m, θ (jB (MvPolynomial.aeval b m)) =
      ∑ l, (Fin.addCases (motive := fun _ => E) e (fun j => θ (jB (b j))) l) *
        jB (MvPolynomial.aeval b (D0 l m)) := by
  classical
  intro m
  induction m using MvPolynomial.induction_on with
  | C x =>
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right, hact.1, hact.2.2.1, MvPolynomial.aeval_C, map_zero,
      mul_zero, Finset.sum_const_zero, add_zero]
    exact he x
  | add p q hp hq =>
    rw [map_add, map_add, map_add, hp, hq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_add, map_add, map_add, mul_add]
  | mul_X p j hp =>
    have hX : ∑ l, (Fin.addCases (motive := fun _ => E) e (fun j => θ (jB (b j))) l) *
        jB (MvPolynomial.aeval b (D0 l (MvPolynomial.X j))) = θ (jB (b j)) := by
      rw [Fin.sum_univ_add]
      simp only [Fin.addCases_left, Fin.addCases_right, hact.2.1, hact.2.2.2, map_zero, mul_zero,
        Finset.sum_const_zero, zero_add]
      rw [Finset.sum_eq_single j]
      · simp
      · intro j' _ hj'; simp [hj']
      · intro h; exact absurd (Finset.mem_univ j) h
    have hsplit : ∀ l, D0 l (p * MvPolynomial.X j) = p * D0 l (MvPolynomial.X j) + MvPolynomial.X j * D0 l p := by
      intro l; rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    simp only [hsplit, map_add, map_mul, MvPolynomial.aeval_X, mul_add, Finset.sum_add_distrib]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp, ← hX]
    rw [Finset.mul_sum, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun l _ => by ring
    · exact Finset.sum_congr rfl fun l _ => by ring

theorem zero_mem_valuationRingIn (K' : IntermediateField k E) (μ : AddValuation K' (WithTop ℤ)) :
    (0 : E) ∈ InvariantIdeals.valuationRingIn K' μ := by
  refine ⟨K'.zero_mem, ?_⟩
  have : (⟨0, K'.zero_mem⟩ : K') = 0 := rfl
  rw [this, AddValuation.map_zero]
  exact le_top

theorem add_mem_valuationRingIn (K' : IntermediateField k E) (μ : AddValuation K' (WithTop ℤ)) {x y : E}
    (hx : x ∈ InvariantIdeals.valuationRingIn K' μ) (hy : y ∈ InvariantIdeals.valuationRingIn K' μ) : x + y ∈ InvariantIdeals.valuationRingIn K' μ := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  refine ⟨K'.add_mem hx1 hy1, ?_⟩
  have : (⟨x + y, K'.add_mem hx1 hy1⟩ : K') = ⟨x, hx1⟩ + ⟨y, hy1⟩ := rfl
  rw [this]
  exact le_trans (le_min hx2 hy2) (AddValuation.map_add μ _ _)

theorem mul_mem_valuationRingIn (K' : IntermediateField k E) (μ : AddValuation K' (WithTop ℤ)) {x y : E}
    (hx : x ∈ InvariantIdeals.valuationRingIn K' μ) (hy : y ∈ InvariantIdeals.valuationRingIn K' μ) : x * y ∈ InvariantIdeals.valuationRingIn K' μ := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  refine ⟨K'.mul_mem hx1 hy1, ?_⟩
  have : (⟨x * y, K'.mul_mem hx1 hy1⟩ : K') = ⟨x, hx1⟩ * ⟨y, hy1⟩ := rfl
  rw [this, AddValuation.map_mul]
  exact add_nonneg hx2 hy2

theorem sum_mem_valuationRingIn (K' : IntermediateField k E) (μ : AddValuation K' (WithTop ℤ)) {ι : Type*} (s : Finset ι)
    (f : ι → E) (h : ∀ i ∈ s, f i ∈ InvariantIdeals.valuationRingIn K' μ) : ∑ i ∈ s, f i ∈ InvariantIdeals.valuationRingIn K' μ :=
  Finset.sum_induction f _ (fun _ _ ha hb => DerivationLift.add_mem_valuationRingIn K' μ ha hb) (DerivationLift.zero_mem_valuationRingIn K' μ) h

theorem latticesInValuationSpans_divisorial_of_le [CharZero k] [IsAlgClosed k] [IsAlgClosed E] (K : IntermediateField k E)
    (hK : Algebra.IsAlgebraic K E) (F : Submodule K (Derivation k K K)) (C : Subalgebra k E) (S : Set E)
    (hfg : C.FG) (hnorm : ∀ x ∈ InvariantIdeals.fractionFieldIn C, IsIntegral C x → x ∈ C)
    (hKC : K ≤ InvariantIdeals.fractionFieldIn C) (hPG2 : InvariantIdeals.LatticesInValuationSpans K F C S)
    (K' : IntermediateField k E) (hfr : InvariantIdeals.fractionFieldIn C ≤ K') (μ : AddValuation K' (WithTop ℤ))
    (hμdiv : Statement.CompleteModels.IsDivisorial k μ) (hC0 : ∀ x ∈ C, x ∈ InvariantIdeals.valuationRingIn K' μ)
    (hS0 : ∀ x ∈ S, x ∈ C → x ∈ InvariantIdeals.valuationMaximalIdealIn K' μ) (hS : S ⊆ C) :
    InvariantIdeals.foliationValuationLattice K F K' μ ⊆ InvariantIdeals.derivationSpan (InvariantIdeals.valuationRingIn K' μ) (InvariantIdeals.foliationLogDerivationExtensions K F C S) := by
  letI : Algebra (InvariantIdeals.fractionFieldIn C) K' := (IntermediateField.inclusion hfr).toRingHom.toAlgebra
  haveI : IsScalarTower k (InvariantIdeals.fractionFieldIn C) K' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : FiniteDimensional (InvariantIdeals.fractionFieldIn C) K' := by
    obtain ⟨A'', ⟨t'', ht''⟩, _, hfr'', -⟩ := hμdiv.2.2
    let ι : K' →ₐ[InvariantIdeals.fractionFieldIn C] E :=
      { toRingHom := (K'.val : K' →+* E)
        commutes' := fun _ => rfl }
    have hint : ∀ x ∈ (t'' : Set K'), IsIntegral (InvariantIdeals.fractionFieldIn C) x := by
      intro x _
      have h1 : IsIntegral (InvariantIdeals.fractionFieldIn C) (ι x) := InvariantIdeals.isIntegral_of_isAlgebraic_of_le K (InvariantIdeals.fractionFieldIn C) hK hKC (x : E)
      exact (isIntegral_algHom_iff ι (fun u v huv => Subtype.ext huv)).1 h1
    haveI : FiniteDimensional (InvariantIdeals.fractionFieldIn C)
        (IntermediateField.adjoin (InvariantIdeals.fractionFieldIn C) (t'' : Set K')) :=
      IntermediateField.finiteDimensional_adjoin hint
    have htop : IntermediateField.adjoin (InvariantIdeals.fractionFieldIn C) (t'' : Set K') = ⊤ := by
      refine eq_top_iff.2 (fun x _ => ?_)
      obtain ⟨p, hp, q, hq, _, rfl⟩ := hfr'' x
      have hle : A'' ≤ (IntermediateField.adjoin (InvariantIdeals.fractionFieldIn C)
          (t'' : Set K')).toSubalgebra.restrictScalars k := by
        rw [← ht'', Algebra.adjoin_le_iff]
        intro z hz
        exact IntermediateField.subset_adjoin (InvariantIdeals.fractionFieldIn C) _ hz
      exact (IntermediateField.adjoin (InvariantIdeals.fractionFieldIn C) (t'' : Set K')).div_mem (hle hp) (hle hq)
    rw [htop] at this
    exact (IntermediateField.topEquiv (F := InvariantIdeals.fractionFieldIn C) (E := K')).toLinearEquiv.finiteDimensional
  have hKfg := InvariantIdeals.top_fg_fractionFieldIn C hfg hnorm
  obtain ⟨e, he, ν₀, hdiv₀, hspec⟩ := Curves.GaloisCharts.exists_divisorial_restrict_eq_nsmul hKfg μ hμdiv
  have hval : ∀ (w : E) (hw1 : w ∈ InvariantIdeals.fractionFieldIn C) (hw2 : w ∈ K'), μ ⟨w, hw2⟩ = e • ν₀ ⟨w, hw1⟩ :=
    fun w hw1 _ => hspec ⟨w, hw1⟩
  have hO : InvariantIdeals.valuationRingIn (InvariantIdeals.fractionFieldIn C) ν₀ ⊆ InvariantIdeals.valuationRingIn K' μ := by
    rintro w ⟨hw, hv⟩
    refine ⟨hfr hw, ?_⟩
    rw [hval w hw (hfr hw)]
    exact nsmul_nonneg hv e
  have hcent : InvariantIdeals.IsDivisorialCenteredOver (InvariantIdeals.fractionFieldIn C) C S ν₀ := by
    refine ⟨hdiv₀, fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨h2, hv⟩ := hC0 x hx
      have h1 : x ∈ InvariantIdeals.fractionFieldIn C := InvariantIdeals.mem_fractionFieldIn_of_mem C hx
      refine ⟨h1, InvariantIdeals.nonneg_of_nsmul_nonneg_withTop he ?_⟩
      rw [← hval x h1 h2]; exact hv
    · obtain ⟨h2, hv⟩ := hS0 x hx (hS hx)
      have h1 : x ∈ InvariantIdeals.fractionFieldIn C := InvariantIdeals.mem_fractionFieldIn_of_mem C (hS hx)
      refine ⟨h1, InvariantIdeals.pos_of_nsmul_pos_withTop he ?_⟩
      rw [← hval x h1 h2]; exact hv
  have hL := (InvariantIdeals.lmu_finiteExtension k E K hK F (InvariantIdeals.fractionFieldIn C) K' hKC hfr ν₀ μ hdiv₀ hμdiv
    ⟨e, he, fun x => hspec x⟩).1
  intro θ hθ
  rw [hL] at hθ
  exact InvariantIdeals.derivationSpan_derivationSpan_subset _ _ _ _ hO (InvariantIdeals.mul_mem_valuationRingIn K' μ) (subset_refl _)
    (InvariantIdeals.derivationSpan_mono _ (hPG2 ν₀ hcent) hθ)

end Gen

section Sys0

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem initialStageLiftsAtDivisorialValuations : InitialStageLiftsAtDivisorialValuations (goodFnOfIsGood (k := k) (E := E)) := by
  classical
  intro hk hk0 hE K hKE F X π V Y CS hcov ρ n P hP c K' s _hs hK' μ hμ θ hθ
  haveI : IsAlgClosed k := hk
  haveI : CharZero k := hk0
  haveI : IsAlgClosed E := hE
  obtain ⟨-, -, -, -, -, -, -, -, hcs, -⟩ := id hcov
  obtain ⟨hbase, -, hadm, hgood, -, hAB, -, -⟩ := hcs c
  have hnA : IsNormalDomE (CS.admissibleCover c) := hadm.2.1
  have hKA : K ≤ InvariantIdeals.fractionFieldIn (CS.admissibleCover c) := le_fracE_of_toE_chart_le K (CS.base c) hbase (CS.admissibleCover c) hadm.1
  have hPA : idealOnChart K X π (CS.admissibleCover c) ⊆ CS.admissibleCover c := fun x hx => hx.1
  have hfrB : InvariantIdeals.fractionFieldIn (CS.chart c) ≤ K' := by
    rw [hK']
    intro x hx
    exact IntermediateField.subset_adjoin k _ (Or.inl hx)
  have hfrA : InvariantIdeals.fractionFieldIn (CS.admissibleCover c) ≤ K' := (InvariantIdeals.fractionFieldIn_le_of_le hAB).trans hfrB
  have hB0 : ∀ x ∈ CS.chart c, x ∈ InvariantIdeals.valuationRingIn K' μ := hμ.2.1
  have hOS := latticesInValuationSpans_divisorial_of_le K hKE F (CS.admissibleCover c) (idealOnChart K X π (CS.admissibleCover c)) hnA.1 (mem_of_isIntegral_of_isNormalDomE hnA) hKA hgood.2 K' hfrA μ
    hμ.1 (fun x hx => hB0 x (hAB hx)) (fun x hx _ => hμ.2.2 x (idealOnChart_subset_of_le' K X π hAB hx)) hPA hθ
  obtain ⟨N, cc, δ, hcc, hδ, hθeq⟩ := hOS
  obtain ⟨hpair, hact, -, θa, -, hδθ, hgenA⟩ := hP c
  have hδTB : ∀ i, δ i ∈ foliationLogTangent K F X π (CS.admissibleCover c) := by
    intro i
    obtain ⟨hF', hC', hP'⟩ := (InvariantIdeals.mem_foliationLogDerivationExtensions_iff K F (CS.admissibleCover c) _ (δ i)).1 (hδ i)
    refine ⟨hF', hC', fun f hf => ?_⟩
    have := hP' f hf.1 ((mem_spanIn_idealOnChart_iff K X π (CS.admissibleCover c) f).2 hf)
    exact (mem_spanIn_idealOnChart_iff K X π (CS.admissibleCover c) _).1 this
  choose fj hfj using fun i => hgenA (δ i) (hδTB i)
  let e : Fin ρ → E := fun a => ∑ i, cc i * (fj i a : E)
  have he_mem : ∀ a, e a ∈ InvariantIdeals.valuationRingIn K' μ := fun a =>
    sum_mem_valuationRingIn K' μ _ _ fun i _ => DerivationLift.mul_mem_valuationRingIn K' μ (hcc i) (hB0 _ (hAB (fj i a).2))
  have hθA : ∀ x : CS.admissibleCover c, θ (x : E) = ∑ a, e a * ((P.δ c a x : CS.admissibleCover c) : E) := by
    intro x
    have hx : ∀ i, δ i (x : E) = ∑ a, (fj i a : E) * θa a x := fun i => hfj i x x.2
    calc θ (x : E) = ∑ i, cc i * δ i x := by
          rw [hθeq, InvariantIdeals.derivation_finsetSum_apply]; simp only [Derivation.smul_apply, smul_eq_mul]
      _ = ∑ i, ∑ a, cc i * ((fj i a : E) * θa a x) := by simp only [hx, Finset.mul_sum]
      _ = ∑ a, ∑ i, cc i * ((fj i a : E) * θa a x) := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun a _ => ?_
          show _ = (∑ i, cc i * (fj i a : E)) * _
          rw [hδθ a x, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by ring
  letI := algebraOfLe (P.base_le c)
  have hkey := derivation_eq_sum_presentation (k := k) (P.δ c) (P.polyAction c) hact (P.generators c) (CS.chart c).val.toRingHom θ e
    (fun x => hθA x)
  let η : Fin (ρ + n) → E :=
    Fin.addCases (motive := fun _ => E) e (fun j => θ ((CS.chart c).val.toRingHom (P.generators c j)))
  have hη : ∀ l, η l ∈ InvariantIdeals.valuationRingIn K' μ := by
    intro l
    refine Fin.addCases (fun a => ?_) (fun j => ?_) l
    · simp only [η, Fin.addCases_left]; exact he_mem a
    · simp only [η, Fin.addCases_right]
      exact hθ.2.2.1 _ (hB0 _ (P.generators c j).2)
  refine ⟨ρ + n, fun l => Pi.single l 1, η, hη, fun m => ?_⟩
  have h1 := hkey m
  show θ ((CS.chart c).val.toRingHom (MvPolynomial.aeval (P.generators c) m)) = _
  rw [h1]
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 1
  have hs : ((initialStageSystem K P).datum c).Δ.action (Pi.single l 1) m = P.polyAction c l m := by
    show ∑ i, (Pi.single l 1 : Fin (ρ + n) → MvPolynomial (Fin n) (CS.admissibleCover c)) i * P.polyAction c i m = _
    simp [Pi.single_apply]
  rw [hs]
  rfl

end Sys0

end Foliation.AllRanks.Global.Stages.DerivationLift

end
