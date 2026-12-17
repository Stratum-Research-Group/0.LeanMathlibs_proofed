import Foliation.AllRanks.Global.Assembly.DerivationNotionComparison
import Foliation.AllRanks.Global.LocalGoodness.LogTangentGenericRank
import Foliation.AllRanks.Global.InvariantIdeals.LogarithmicLatticeCriterion
import Foliation.AllRanks.Global.InvariantIdeals.LogarithmicDerivationsExtended
import Foliation.AllRanks.Global.Assembly.KummerChartTangentReadings

open Foliation.Statement.RationalCharts Foliation.Statement.CompleteModels Foliation.AllRanks.Global.Assembly

universe u

namespace Foliation.AllRanks.Global.Assembly

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem fractionField_derivation_ext_of_eq_on_subalgebra (C : Subalgebra k E) (φ ψ : Derivation k (InvariantIdeals.fractionFieldIn C) (InvariantIdeals.fractionFieldIn C))
    (h : ∀ c : C, φ (toFractionFieldIn C c) = ψ (toFractionFieldIn C c)) : φ = ψ := by
  ext z
  obtain ⟨a, ha, b, hb, hb0, hz⟩ := InvariantIdeals.exists_div_ne_zero_of_mem_fractionFieldIn (z : E) z.2
  have hb0' : toFractionFieldIn C ⟨b, hb⟩ ≠ 0 := fun h0 => hb0 (congrArg Subtype.val h0)
  have hzab : z * toFractionFieldIn C ⟨b, hb⟩ = toFractionFieldIn C ⟨a, ha⟩ := by
    apply Subtype.ext
    show (z : E) * b = a
    rw [hz, div_mul_cancel₀ _ hb0]
  have e1 := congrArg φ hzab
  have e2 := congrArg ψ hzab
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, h ⟨a, ha⟩, h ⟨b, hb⟩] at e1
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at e2
  have : (φ z - ψ z) * toFractionFieldIn C ⟨b, hb⟩ = 0 := by linear_combination e1 - e2
  exact congrArg Subtype.val (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hb0'))

theorem derivation_mapsTo_fractionField_of_extends (C : Subalgebra k E) (η : Derivation k E E) (δ : Derivation k C C)
    (h : ∀ c : C, η c = ((δ c : C) : E)) : ∀ z ∈ InvariantIdeals.fractionFieldIn C, η z ∈ InvariantIdeals.fractionFieldIn C :=
  fun _ hz => InvariantIdeals.der_mem_fractionFieldIn C η (fun c hc => by
    have e := h ⟨c, hc⟩
    simp only at e
    rw [e]; exact (δ ⟨c, hc⟩).2) hz

theorem derivation_restrict_fractionField_extends (C : Subalgebra k E) (η : Derivation k E E) (δ : Derivation k C C)
    (h : ∀ c : C, η c = ((δ c : C) : E)) :
    letI : Algebra C (InvariantIdeals.fractionFieldIn C) := (toFractionFieldIn C).toAlgebra
    Local.GoodLocus.ExtendsDerivation (derivationRestrictIntermediateField (InvariantIdeals.fractionFieldIn C) η (derivation_mapsTo_fractionField_of_extends C η δ h)) δ := by
  letI : Algebra C (InvariantIdeals.fractionFieldIn C) := (toFractionFieldIn C).toAlgebra
  intro b
  apply Subtype.ext
  exact h b

theorem derivation_restrict_fractionField_eq_of_extends (C : Subalgebra k E) (η : Derivation k E E) (δ : Derivation k C C)
    (h : ∀ c : C, η c = ((δ c : C) : E)) (ψ : Derivation k (InvariantIdeals.fractionFieldIn C) (InvariantIdeals.fractionFieldIn C)) :
    letI : Algebra C (InvariantIdeals.fractionFieldIn C) := (toFractionFieldIn C).toAlgebra
    Local.GoodLocus.ExtendsDerivation ψ δ → ∀ z : InvariantIdeals.fractionFieldIn C, η z = ((ψ z : InvariantIdeals.fractionFieldIn C) : E) := by
  letI : Algebra C (InvariantIdeals.fractionFieldIn C) := (toFractionFieldIn C).toAlgebra
  intro hψ z
  have he : derivationRestrictIntermediateField (InvariantIdeals.fractionFieldIn C) η (derivation_mapsTo_fractionField_of_extends C η δ h) = ψ :=
    fractionField_derivation_ext_of_eq_on_subalgebra C _ _ fun c => by
      rw [show toFractionFieldIn C c = algebraMap C (InvariantIdeals.fractionFieldIn C) c from rfl, derivation_restrict_fractionField_extends C η δ h c, hψ c]
  rw [← he]
  rfl

variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K))

set_option maxHeartbeats 1000000 in

theorem preservingDerivationsInValuationSpan_of_lmu_subset_derivationSpan (C : Subalgebra k E) (T : Submodule C (Derivation k C C)) (hT : T ≤ foliationOn K F C)
    (μ : AddValuation (InvariantIdeals.fractionFieldIn C) (WithTop ℤ)) :
    letI : Algebra C (InvariantIdeals.fractionFieldIn C) := (toFractionFieldIn C).toAlgebra
    InvariantIdeals.foliationValuationLattice K F (InvariantIdeals.fractionFieldIn C) μ ⊆
        InvariantIdeals.derivationSpan (InvariantIdeals.valuationRingIn (InvariantIdeals.fractionFieldIn C) μ) (InvariantIdeals.derivationExtensions K F C T) →
      Local.GoodLocus.PreservingDerivationsInValuationSpan μ T := by
  letI : Algebra C (InvariantIdeals.fractionFieldIn C) := (toFractionFieldIn C).toAlgebra
  intro hsub φ hφ
  have hlift : ∃ θ ∈ extendedFoliation K F, ∀ z : InvariantIdeals.fractionFieldIn C, θ z = ((φ z : InvariantIdeals.fractionFieldIn C) : E) := by
    induction hφ using Submodule.span_induction with
    | mem ψ hψ =>
      obtain ⟨δ, hδT, hδ⟩ := hψ
      obtain ⟨η, hηF, hη⟩ := hT hδT
      exact ⟨η, hηF, derivation_restrict_fractionField_eq_of_extends C η δ (fun c => hη c) ψ hδ⟩
    | zero => exact ⟨0, zero_mem _, fun z => by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨θx, hxF, hx⟩ := hx
      obtain ⟨θy, hyF, hy⟩ := hy
      exact ⟨θx + θy, add_mem hxF hyF, fun z => by
        rw [Derivation.add_apply, Derivation.add_apply, hx, hy, IntermediateField.coe_add]⟩
    | smul a x _ hx =>
      obtain ⟨θx, hxF, hx⟩ := hx
      exact ⟨(a : E) • θx, Submodule.smul_mem _ _ hxF, fun z => by
        rw [Derivation.smul_apply, Derivation.smul_apply, hx, smul_eq_mul, smul_eq_mul, IntermediateField.coe_mul]⟩
  intro hlam
  obtain ⟨θ, hθF, hθ⟩ := hlift
  have hval : ∀ (y : E) (hy : y ∈ InvariantIdeals.fractionFieldIn C), ∃ h' : θ y ∈ InvariantIdeals.fractionFieldIn C,
      (⟨θ y, h'⟩ : InvariantIdeals.fractionFieldIn C) = φ ⟨y, hy⟩ :=
    fun y hy => ⟨by rw [hθ ⟨y, hy⟩]; exact (φ ⟨y, hy⟩).2, Subtype.ext (hθ ⟨y, hy⟩)⟩
  have hθL : θ ∈ InvariantIdeals.foliationValuationLattice K F (InvariantIdeals.fractionFieldIn C) μ := by
    refine ⟨hθF, fun y hy => (hval y hy).1, ?_, ?_⟩
    · rintro y ⟨hy, h0⟩
      obtain ⟨h', he⟩ := hval y hy
      refine ⟨h', ?_⟩
      rw [he]
      exact le_trans h0 (hlam _)
    · rintro y ⟨hy, h0⟩
      obtain ⟨h', he⟩ := hval y hy
      refine ⟨h', ?_⟩
      rw [he]
      exact lt_of_lt_of_le h0 (hlam _)
  obtain ⟨n, c, δs, hc, hδs, hsum⟩ := hsub hθL
  have hδs' : ∀ i, ∃ δ ∈ T, ∀ s : C, δs i s = ((δ s : C) : E) := fun i => (hδs i).2
  choose δ hδT hδ using hδs'
  refine ⟨n, fun i => ⟨c i, (hc i).1⟩, fun i => derivationRestrictIntermediateField (InvariantIdeals.fractionFieldIn C) (δs i) (derivation_mapsTo_fractionField_of_extends C (δs i) (δ i) (hδ i)),
    fun i => (hc i).2, fun i => ⟨δ i, hδT i, derivation_restrict_fractionField_extends C (δs i) (δ i) (hδ i)⟩, ?_⟩
  ext z
  rw [← hθ z, hsum, derivation_sum_smul_apply', derivation_sum_smul_apply', IntermediateField.coe_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [IntermediateField.coe_mul]
  rfl

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 2000000 in

theorem restrict_mem_span_derivationExtensions_of_free_rank [CharZero k] (hK : Algebra.IsAlgebraic K E) [Module.Finite K F] (C : Subalgebra k E)
    (hKC : K ≤ InvariantIdeals.fractionFieldIn C) (T : Submodule C (Derivation k C C)) (hT : T ≤ foliationOn K F C) [Module.Free C T]
    [Module.Finite C T] (hrk : Module.finrank C T = Module.finrank K F) (θ : Derivation k E E) (hθF : θ ∈ extendedFoliation K F)
    (hθP : ∀ z ∈ InvariantIdeals.fractionFieldIn C, θ z ∈ InvariantIdeals.fractionFieldIn C) :
    letI : Algebra C (InvariantIdeals.fractionFieldIn C) := (toFractionFieldIn C).toAlgebra
    derivationRestrictIntermediateField (InvariantIdeals.fractionFieldIn C) θ hθP ∈ Submodule.span (InvariantIdeals.fractionFieldIn C) (Local.GoodLocus.fractionFieldExtensions (L := InvariantIdeals.fractionFieldIn C) T) := by
  letI : Algebra C (InvariantIdeals.fractionFieldIn C) := (toFractionFieldIn C).toAlgebra
  by_cases hρ : Module.finrank K F = 0
  · obtain ⟨θb, -, hiff⟩ := InvariantIdeals.extendedFoliation_inter_derivationsPreserving K (InvariantIdeals.fractionFieldIn C) hK hKC F
    obtain ⟨cf, -, hθe⟩ := (hiff θ).1 ⟨hθF, hθP⟩
    have h0 : derivationRestrictIntermediateField (InvariantIdeals.fractionFieldIn C) θ hθP = 0 := by
      ext z
      show θ (z : E) = _
      rw [hθe]
      have : IsEmpty (Fin (Module.finrank K F)) := by rw [hρ]; infer_instance
      simp
    rw [h0]
    exact zero_mem _
  haveI : IsFractionRing C (InvariantIdeals.fractionFieldIn C) :=
    InvariantIdeals.algebraOfLe_isFractionRing (InvariantIdeals.fractionFieldIn C) C (fun a ha => IntermediateField.subset_adjoin k _ ha)
      (fun x hx => InvariantIdeals.exists_div_ne_zero_of_mem_fractionFieldIn x hx)
  let b : Module.Basis (Module.Free.ChooseBasisIndex C T) C T := Module.Free.chooseBasis C T
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex C T) = Module.finrank K F := by
    rw [← hrk, Module.finrank_eq_card_chooseBasisIndex]
  have hmem : ∀ i, ((b i : T) : Derivation k C C) ∈ foliationOn K F C := fun i => hT (b i).2
  choose η hηF hη using hmem
  have hVL : ∀ i, η i ∈ LocalGoodness.fracPreservingSubmodule K F C := fun i => ⟨hηF i, derivation_mapsTo_fractionField_of_extends C (η i) _ (hη i)⟩
  let v : Module.Free.ChooseBasisIndex C T → LocalGoodness.fracPreservingSubmodule K F C := fun i => ⟨η i, hVL i⟩
  have hli : LinearIndependent (InvariantIdeals.fractionFieldIn C) v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors C) Finset.univ g
    choose cI hcI using fun j => hd j (Finset.mem_univ j)
    have hd0 : ((d : C) : E) ≠ 0 := fun h0 =>
      (mem_nonZeroDivisors_iff_ne_zero.1 d.2) (Subtype.ext h0)
    have hcE : ∀ j, ((cI j : C) : E) = ((d : C) : E) * ((g j : InvariantIdeals.fractionFieldIn C) : E) := fun j => by
      have := congrArg Subtype.val (hcI j)
      rw [Algebra.smul_def] at this
      exact this
    have hgE : ∑ j, ((g j : InvariantIdeals.fractionFieldIn C) : E) • η j = 0 := by
      have h := congrArg Subtype.val hg
      rw [Submodule.coe_sum, Submodule.coe_zero] at h
      rw [← h]
      exact Finset.sum_congr rfl (fun j _ => Derivation.ext fun _ => rfl)
    have hsumT : ∑ j, cI j • b j = 0 := by
      apply Subtype.ext
      apply Derivation.ext
      intro s
      apply Subtype.ext
      have h1 : (((∑ j, cI j • b j : T) : Derivation k C C) s : E) = ∑ j, ((cI j : C) : E) * η j s := by
        rw [Submodule.coe_sum, InvariantIdeals.derivation_finsetSum_apply, AddSubmonoidClass.coe_finsetSum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Submodule.coe_smul, Derivation.smul_apply, smul_eq_mul, Subalgebra.coe_mul, hη j s]
      have h2 : ∑ j, ((cI j : C) : E) * η j s =
          ((d : C) : E) * (∑ j, ((g j : InvariantIdeals.fractionFieldIn C) : E) • η j) s := by
        rw [InvariantIdeals.derivation_finsetSum_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Derivation.smul_apply, smul_eq_mul, hcE j, mul_assoc]
      refine h1.trans ?_
      rw [h2, hgE]
      simp
    have hci := Fintype.linearIndependent_iff.1 b.linearIndependent cI hsumT i
    have : ((d : C) : E) * ((g i : InvariantIdeals.fractionFieldIn C) : E) = 0 := by rw [← hcE i, hci]; rfl
    exact Subtype.ext ((mul_eq_zero.1 this).resolve_left hd0)
  haveI : Module.Finite (InvariantIdeals.fractionFieldIn C) (LocalGoodness.fracPreservingSubmodule K F C) :=
    Module.finite_of_finrank_pos (by rw [LocalGoodness.finrank_fracPreservingSubmodule K F hK C hKC]; exact Nat.pos_of_ne_zero hρ)
  have hsp := hli.span_eq_top_of_card_eq_finrank' (by rw [hcard, LocalGoodness.finrank_fracPreservingSubmodule K F hK C hKC])
  have hθV : (⟨θ, ⟨hθF, hθP⟩⟩ : LocalGoodness.fracPreservingSubmodule K F C) ∈ Submodule.span (InvariantIdeals.fractionFieldIn C) (Set.range v) := by
    rw [hsp]; exact Submodule.mem_top
  obtain ⟨a, ha⟩ := Submodule.mem_span_range_iff_exists_fun _ |>.1 hθV
  have heq : derivationRestrictIntermediateField (InvariantIdeals.fractionFieldIn C) θ hθP =
      ∑ i, a i • derivationRestrictIntermediateField (InvariantIdeals.fractionFieldIn C) (η i) (derivation_mapsTo_fractionField_of_extends C (η i) _ (hη i)) := by
    ext z
    have h : ((∑ i, a i • v i : LocalGoodness.fracPreservingSubmodule K F C) : Derivation k E E) (z : E) = θ z := by rw [ha]
    rw [Submodule.coe_sum, InvariantIdeals.derivation_finsetSum_apply] at h
    rw [derivationRestrictIntermediateField_coe, ← h, InvariantIdeals.derivation_finsetSum_apply, IntermediateField.coe_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rfl
  rw [heq]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨(b i : Derivation k C C), (b i).2, derivation_restrict_fractionField_extends C (η i) _ (hη i)⟩)

set_option maxHeartbeats 1000000 in

theorem lmu_subset_derivationSpan_of_preservingDerivationsInValuationSpan [CharZero k] (hK : Algebra.IsAlgebraic K E) (hF : F.FG) (C : Subalgebra k E)
    (hKC : K ≤ InvariantIdeals.fractionFieldIn C) (T : Submodule C (Derivation k C C)) (hT : T ≤ foliationOn K F C) (hfree : Module.Free C T)
    (hfin : Module.Finite C T) (hrk : Module.finrank C T = Module.finrank K F)
    (μ : AddValuation (InvariantIdeals.fractionFieldIn C) (WithTop ℤ)) (hdiv : IsDivisorial k μ) :
    letI : Algebra C (InvariantIdeals.fractionFieldIn C) := (toFractionFieldIn C).toAlgebra
    Local.GoodLocus.PreservingDerivationsInValuationSpan μ T → InvariantIdeals.foliationValuationLattice K F (InvariantIdeals.fractionFieldIn C) μ ⊆
      InvariantIdeals.derivationSpan (InvariantIdeals.valuationRingIn (InvariantIdeals.fractionFieldIn C) μ) (InvariantIdeals.derivationExtensions K F C T) := by
  letI : Algebra C (InvariantIdeals.fractionFieldIn C) := (toFractionFieldIn C).toAlgebra
  haveI : Module.Finite K F := Module.Finite.iff_fg.2 hF
  intro hLP θ hθ
  obtain ⟨hθF, hθP, hθO, hθM⟩ := hθ
  have hA := restrict_mem_span_derivationExtensions_of_free_rank K F hK C hKC T hT hrk θ hθF hθP
  have hB : Local.GoodLocus.PreservesValuation μ (derivationRestrictIntermediateField (InvariantIdeals.fractionFieldIn C) θ hθP) := by
    obtain ⟨s, hs⟩ := hdiv.2.1 1
    have hdl := InvariantIdeals.val_dlog_nonneg μ (fun z => derivationRestrictIntermediateField (InvariantIdeals.fractionFieldIn C) θ hθP z)
      (fun x y => by rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul])
      (fun z hz => by
        obtain ⟨h', h0⟩ := hθO (z : E) ⟨z.2, hz⟩
        exact h0)
      (fun z hz => by
        obtain ⟨h', h0⟩ := hθM (z : E) ⟨z.2, hz⟩
        exact h0) s hs
    intro g
    by_cases hg : g = 0
    · subst hg
      rw [Derivation.map_zero]
    · have e : derivationRestrictIntermediateField (InvariantIdeals.fractionFieldIn C) θ hθP g = (derivationRestrictIntermediateField (InvariantIdeals.fractionFieldIn C) θ hθP g / g) * g := by
        rw [div_mul_cancel₀ _ hg]
      rw [e, AddValuation.map_mul]
      exact le_add_of_nonneg_left (hdl g hg)
  obtain ⟨n, a, D, ha, hD, hsum⟩ := hLP _ hA hB
  choose δ hδ hext using hD
  choose θi hθiF hθi using fun i => hT (hδ i)
  refine ⟨n, fun i => (a i : E), θi, fun i => ⟨(a i).2, ha i⟩, fun i => ⟨hθiF i, δ i, hδ i, hθi i⟩, ?_⟩
  apply InvariantIdeals.derivation_ext_of_agree_on_chart K hK C hKC
  intro c hc
  have h1 : θ c = ((derivationRestrictIntermediateField (InvariantIdeals.fractionFieldIn C) θ hθP ⟨c, IntermediateField.subset_adjoin k _ hc⟩ :
      InvariantIdeals.fractionFieldIn C) : E) := rfl
  rw [h1, hsum, derivation_sum_smul_apply', derivation_sum_smul_apply', IntermediateField.coe_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [IntermediateField.coe_mul]
  have h2 : ((D i ⟨c, IntermediateField.subset_adjoin k _ hc⟩ : InvariantIdeals.fractionFieldIn C) : E) = ((δ i ⟨c, hc⟩ : C) : E) :=
    congrArg Subtype.val (hext i ⟨c, hc⟩)
  rw [h2, hθi i ⟨c, hc⟩]

end Foliation.AllRanks.Global.Assembly

namespace Foliation.AllRanks.Global.Assembly

theorem divisorialSpanCriterionIff : DivisorialSpanCriterionIff.{u} := by
  intro k E _ _ _ _ K hK F hF C hKC T hT hfree hfin hrk μ hdiv
  exact ⟨preservingDerivationsInValuationSpan_of_lmu_subset_derivationSpan K F C T hT μ,
    lmu_subset_derivationSpan_of_preservingDerivationsInValuationSpan K F hK hF C hKC T hT hfree hfin hrk μ hdiv⟩

end Foliation.AllRanks.Global.Assembly
