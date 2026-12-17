import Foliation.Curves.LocalToGlobal.DerivationPreservesHenselisation
import Foliation.CodimOne.CurvesInputs.ChartConstantInValueGroup
import Foliation.Curves.LocalToGlobal.DerivationBasisStatement
import Foliation.CodimOne.CurvesInputs.StandardRingHypotheses
namespace Foliation.CodimOne.CurvesInputs end Foliation.CodimOne.CurvesInputs

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations Local.BoundedCase CoordinateDerivation CodimOne.CurvesInputs

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

namespace StrictHenselianSetting

variable {S : StrictHenselianSetting k Ω E}

section Ev
variable (hS : S.IsStandardRings)
include hS

theorem _root_.Foliation.CodimOne.CurvesInputs.ev_zero : S.residueEval 0 = 0 := by
  have h := hS.residueEval_add 0 S.strictHenselization.zero_mem 0 S.strictHenselization.zero_mem
  rw [add_zero] at h
  have h2 : S.residueEval 0 + S.residueEval 0 = S.residueEval 0 + 0 := by rw [add_zero]; exact h.symm
  exact add_left_cancel h2

theorem _root_.Foliation.CodimOne.CurvesInputs.ev_one : S.residueEval 1 = 1 := by
  have := hS.residueEval_algebraMap 1; rwa [map_one, map_one] at this

theorem _root_.Foliation.CodimOne.CurvesInputs.ev_sub_of_mem_Osh' {a b : E} (ha : a ∈ S.strictHenselization) (hb : b ∈ S.strictHenselization) : S.residueEval (a - b) = S.residueEval a - S.residueEval b := by
  have h := hS.residueEval_add (a - b) (S.strictHenselization.sub_mem ha hb) b hb
  rw [sub_add_cancel] at h
  rw [h]; ring

theorem _root_.Foliation.CodimOne.CurvesInputs.ev_finsetSum_of_mem_Osh {ι : Type*} (s : Finset ι) (f : ι → E) (hf : ∀ i ∈ s, f i ∈ S.strictHenselization) :
    S.residueEval (∑ i ∈ s, f i) = ∑ i ∈ s, S.residueEval (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [CodimOne.CurvesInputs.ev_zero hS]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      hS.residueEval_add _ (hf i (Finset.mem_insert_self _ _)) _
        (sum_mem fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

theorem _root_.Foliation.CodimOne.CurvesInputs.ev_pow_of_mem_Osh {a : E} (ha : a ∈ S.strictHenselization) (n : ℕ) : S.residueEval (a ^ n) = S.residueEval a ^ n := by
  induction n with
  | zero => simp [CodimOne.CurvesInputs.ev_one hS]
  | succ n ih => rw [pow_succ, hS.residueEval_mul _ (pow_mem ha n) _ ha, ih, pow_succ]

theorem _root_.Foliation.CodimOne.CurvesInputs.Osharp_le_Osh : S.kummerNormalization ≤ S.strictHenselization := hS.kummerNormalization_le

theorem _root_.Foliation.CodimOne.CurvesInputs.ev_eq_zero_of_not_isUnit_Osharp (x : S.kummerNormalization) (hx : ¬ IsUnit x) : S.residueEval x = 0 := by
  obtain ⟨hle, hloc, -⟩ := hS.strictHenselization_indEtale
  obtain ⟨inst, hmax⟩ := hS.strictHenselization_henselian
  have : IsLocalRing S.strictHenselization := inst.toIsLocalRing
  have hnu : ¬ IsUnit (Subalgebra.inclusion hle x) := fun hu => hx (hloc.map_nonunit x hu)
  exact (hmax (Subalgebra.inclusion hle x)).1 ((IsLocalRing.mem_maximalIdeal _).2 hnu)

theorem _root_.Foliation.CodimOne.CurvesInputs.not_isUnit_Osharp_of_ev_eq_zero (x : S.kummerNormalization) (hx : S.residueEval x = 0) : ¬ IsUnit x := by
  rintro ⟨u, rfl⟩
  have h1 : ((u : S.kummerNormalization) : E) * (((u⁻¹ : S.kummerNormalizationˣ) : S.kummerNormalization) : E) = 1 :=
    congrArg Subtype.val u.mul_inv
  have h2 := congrArg S.residueEval h1
  rw [hS.residueEval_mul _ (hS.kummerNormalization_le (u : S.kummerNormalization).2) _ (hS.kummerNormalization_le ((u⁻¹ : S.kummerNormalizationˣ) : S.kummerNormalization).2), hx,
    zero_mul, CodimOne.CurvesInputs.ev_one hS] at h2
  exact zero_ne_one h2

theorem _root_.Foliation.CodimOne.CurvesInputs.isUnit_Osharp_iff_ev_ne_zero' (x : S.kummerNormalization) : IsUnit x ↔ S.residueEval x ≠ 0 :=
  ⟨fun hu h0 => not_isUnit_Osharp_of_ev_eq_zero hS x h0 hu, fun h => by
    by_contra hnu; exact h (ev_eq_zero_of_not_isUnit_Osharp hS x hnu)⟩

def _root_.Foliation.CodimOne.CurvesInputs.paramIdeal (S : StrictHenselianSetting k Ω E) : Ideal S.kummerNormalization := Ideal.span {a | ∃ i, (a : E) = S.regularParams i}

theorem _root_.Foliation.CodimOne.CurvesInputs.mem_paramIdeal_iff (x : S.kummerNormalization) : x ∈ paramIdeal S ↔ S.residueEval x = 0 := by
  obtain ⟨inst, hspan, -⟩ := hS.kummerNormalization_regular
  unfold paramIdeal
  rw [hspan, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_Osharp_iff_ev_ne_zero' hS, not_not]

theorem _root_.Foliation.CodimOne.CurvesInputs.ev_n_eq_zero (i : Fin S.dim) : S.residueEval (S.regularParams i) = 0 := by
  have : (⟨S.regularParams i, hS.regularParams_mem i⟩ : S.kummerNormalization) ∈ paramIdeal S := Ideal.subset_span ⟨i, rfl⟩
  exact (mem_paramIdeal_iff hS _).1 this

theorem _root_.Foliation.CodimOne.CurvesInputs.inv_mem_Osharp_of_ev_ne_zero' {x : E} (hx : x ∈ S.kummerNormalization) (h : S.residueEval x ≠ 0) : x⁻¹ ∈ S.kummerNormalization := by
  obtain ⟨u, hu⟩ := (isUnit_Osharp_iff_ev_ne_zero' hS ⟨x, hx⟩).2 h
  have h1 : x * (((u⁻¹ : S.kummerNormalizationˣ) : S.kummerNormalization) : E) = 1 := by
    have := congrArg Subtype.val u.mul_inv; rw [hu] at this; exact this
  rw [← eq_inv_of_mul_eq_one_right h1]
  exact (((u⁻¹ : S.kummerNormalizationˣ) : S.kummerNormalization)).2

theorem _root_.Foliation.CodimOne.CurvesInputs.O_subset_K : (S.localRing : Set E) ⊆ S.functionField := by
  intro z hz
  rw [hS.localRing_eq] at hz
  obtain ⟨a, b, -, rfl⟩ := hz
  exact S.functionField.div_mem (hS.affineRing_le a.2) (hS.affineRing_le b.2)

theorem _root_.Foliation.CodimOne.CurvesInputs.O_le_Osharp : S.localRing ≤ S.kummerNormalization := by
  intro h hh
  have hm : h ∈ (S.kummerNormalization : Set E) := by
    rw [hS.kummerNormalization_eq]
    refine ⟨?_, ?_⟩
    · exact IntermediateField.algebraMap_mem _ (⟨h, CodimOne.CurvesInputs.O_subset_K hS hh⟩ : S.functionField)
    · exact isIntegral_algebraMap (x := (⟨h, hh⟩ : S.localRing))
  exact hm

theorem _root_.Foliation.CodimOne.CurvesInputs.residueCoordLift_mem_O_and_inv_mem_O (p : S.CoordIndex) : S.residueCoordLift p ∈ S.localRing ∧ (S.residueCoordLift p)⁻¹ ∈ S.localRing := by
  obtain ⟨a, b, ha, hb, he⟩ := hS.residueCoordLift_fraction p
  have hO : ∀ z : E, (∃ a b : S.affineRing, b ∉ S.centrePrime ∧ z = (a : E) / (b : E)) → z ∈ S.localRing := by
    intro z hz
    have : z ∈ (S.localRing : Set E) := by rw [hS.localRing_eq]; exact hz
    exact this
  refine ⟨hO _ ⟨a, b, hb, he⟩, hO _ ⟨b, a, ha, ?_⟩⟩
  rw [he, inv_div]

theorem _root_.Foliation.CodimOne.CurvesInputs.ev_residueCoordLift_eq_residueCoord (p : S.CoordIndex) : S.residueEval (S.residueCoordLift p) = S.residueCoord p := by
  rw [hS.residueEval_eq_residueMap _ (residueCoordLift_mem_O_and_inv_mem_O hS p).1, hS.residueMap_residueCoordLift]

theorem _root_.Foliation.CodimOne.CurvesInputs.residueCoordLift_ne_zero (p : S.CoordIndex) (hp : S.residueCoord p ≠ 0) : S.residueCoordLift p ≠ 0 := by
  intro h0
  apply hp
  rw [← ev_residueCoordLift_eq_residueCoord hS p, h0, CodimOne.CurvesInputs.ev_zero hS]

end Ev

end StrictHenselianSetting

end Foliation.Curves.LocalToGlobal

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations Local.BoundedCase CoordinateDerivation CodimOne.CurvesInputs

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

namespace StrictHenselianSetting

variable {S : StrictHenselianSetting k Ω E}

theorem _root_.Foliation.CodimOne.CurvesInputs.coe_toAlgClosureInCompletion_of_mem_Ka {K : IntermediateField k Ω} {a : Ω} (ha : a ∈ algClosureInCompletion K) : ((toAlgClosureInCompletion K a : algClosureInCompletion K) : Ω) = a := by
  unfold toAlgClosureInCompletion; rw [dif_pos ha]

theorem _root_.Foliation.CodimOne.CurvesInputs.tower_L_le_relAlgClosure_adjoin_residueCoord (hS : S.IsStandardRings) :
    ∀ j, S.extendedTower.stageField S.frame j ≤ relAlgClosure (IntermediateField.adjoin k (Set.range S.residueCoord)) := by
  intro j
  induction j with
  | zero =>
    show relAlgClosure (frameField S.frame) ≤ _
    apply relAlgClosure_mono
    unfold frameField
    rw [IntermediateField.adjoin_le_iff]
    rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact IntermediateField.subset_adjoin _ _ ⟨.inl i, rfl⟩
    · exact IntermediateField.subset_adjoin _ _ ⟨.inr (.inl j), rfl⟩
  | succ j ih =>
    by_cases h : j < S.extendedTower.numBlocks
    · rw [S.extendedTower.L_succ_of_lt S.frame h]
      apply relAlgClosure_le_relAlgClosure_of_le_relAlgClosure
      rw [IntermediateField.adjoin_le_iff]
      refine Set.union_subset ih ?_
      rintro _ ⟨t, rfl⟩
      exact le_relAlgClosure _ (IntermediateField.subset_adjoin _ _ ⟨.inr (.inr ⟨⟨j, h⟩, t⟩), rfl⟩)
    · rw [S.extendedTower.L_succ_of_not_lt S.frame h]; exact ih

section PartA
variable (hS : S.IsStandardRings)
include hS

theorem _root_.Foliation.CodimOne.CurvesInputs.ev_mem_Ka_of_mem_Osharp {h : E} (hh : h ∈ S.kummerNormalization) : S.residueEval h ∈ algClosureInCompletion S.residueField := le_relAlgClosure _ (hS.residueEval_mem_residueField h hh)

end PartA

end StrictHenselianSetting

end Foliation.Curves.LocalToGlobal

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations Local.BoundedCase CoordinateDerivation CodimOne.CurvesInputs

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

namespace StrictHenselianSetting

variable {S : StrictHenselianSetting k Ω E}

end StrictHenselianSetting

end Foliation.Curves.LocalToGlobal

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations Local.BoundedCase CoordinateDerivation CodimOne.CurvesInputs HenselisationDerivation

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

namespace StrictHenselianSetting

variable {S : StrictHenselianSetting k Ω E}

theorem _root_.Foliation.CodimOne.CurvesInputs.one_mem_liftFieldAlgClosure' (hS : S.IsStandardRings) : (1 : E) ∈ S.liftFieldAlgClosure := ⟨S.strictHenselization.one_mem, isAlgebraic_one⟩

theorem _root_.Foliation.CodimOne.CurvesInputs.zero_mem_liftFieldAlgClosure' : (0 : E) ∈ S.liftFieldAlgClosure := ⟨S.strictHenselization.zero_mem, isAlgebraic_zero⟩

theorem _root_.Foliation.CodimOne.CurvesInputs.up_spec_of_mem_ev_image_liftFieldAlgClosure {a : Ω} (h : ∃ b, b ∈ S.liftFieldAlgClosure ∧ S.residueEval b = a) : S.residueEvalInv a ∈ S.liftFieldAlgClosure ∧ S.residueEval (S.residueEvalInv a) = a := by
  unfold residueEvalInv; rw [dif_pos h]; exact h.choose_spec

theorem _root_.Foliation.CodimOne.CurvesInputs.up_ev_eq_of_ev_injOn_liftFieldAlgClosure (hinj : ∀ a ∈ S.liftFieldAlgClosure, ∀ b ∈ S.liftFieldAlgClosure, S.residueEval a = S.residueEval b → a = b) {b : E} (hb : b ∈ S.liftFieldAlgClosure) :
    S.residueEvalInv (S.residueEval b) = b := by
  obtain ⟨h1, h2⟩ := up_spec_of_mem_ev_image_liftFieldAlgClosure (S := S) ⟨b, hb, rfl⟩
  exact hinj _ h1 _ hb h2

theorem _root_.Foliation.CodimOne.CurvesInputs.omega_zero_eq_n (hS : S.IsStandardRings) (hinj : ∀ a ∈ S.liftFieldAlgClosure, ∀ b ∈ S.liftFieldAlgClosure, S.residueEval a = S.residueEval b → a = b) (j : Fin S.dim) :
    S.scaledParam (fun _ => 0) j = S.regularParams j := by
  unfold scaledParam liftedMonomial
  rw [Local.Derivations.xpow_zero (isMonomialFrame_of_isStdRg' hS)]
  have : S.residueEvalInv 1 = 1 := by
    have := up_ev_eq_of_ev_injOn_liftFieldAlgClosure hinj (CodimOne.CurvesInputs.one_mem_liftFieldAlgClosure' hS); rwa [CodimOne.CurvesInputs.ev_one hS] at this
  rw [this, div_one]

end StrictHenselianSetting

end Foliation.Curves.LocalToGlobal
