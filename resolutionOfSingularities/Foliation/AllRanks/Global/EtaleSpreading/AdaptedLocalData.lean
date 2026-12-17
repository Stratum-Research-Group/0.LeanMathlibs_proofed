import Foliation.AllRanks.Global.EtaleSpreading.LogTangentAtStalk
import Foliation.AllRanks.Global.EtaleSpreading.GoodLocusReduction
import Foliation.AllRanks.Global.EtaleSpreading.CentreGeneratorMonomial

universe u

set_option linter.style.haveILetI false

namespace Foliation.AllRanks.Global.EtaleSpreading

open Compat.Torification
open Statement.RationalCharts Curves.GlobalStep LocalGoodness Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem exists_point_of_prime (K : IntermediateField k E) (A : Subalgebra k K) (p : Ideal (Statement.mapToExtension K A))
    (hp : p.IsPrime) : ∃ R ∈ Desingularization.LogRegularModels.spec A, Statement.mapToExtension K R = localizationAt (Statement.mapToExtension K A) p := by
  let eA : A ≃ₐ[k] Statement.mapToExtension K A := A.equivMapOfInjective K.val Subtype.val_injective
  have heA : ∀ a : A, ((eA a : Statement.mapToExtension K A) : E) = ((a : K) : E) := fun a => rfl
  let p₀ : Ideal A := p.comap (eA : A →+* Statement.mapToExtension K A)
  have hp₀ : p₀.IsPrime := Ideal.comap_isPrime _ _
  refine ⟨Desingularization.LogRegularModels.localizationAt A p₀, ⟨p₀, hp₀, rfl⟩, le_antisymm ?_ ?_⟩
  · show (Desingularization.LogRegularModels.localizationAt A p₀).map K.val ≤ _
    rw [Subalgebra.map_le]
    apply Algebra.adjoin_le
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact Local.Slicing.mem_localizationAt_of_mem (Statement.mapToExtension K A) hp ⟨((x : K) : E), Subalgebra.mem_map.2 ⟨x, hx, rfl⟩⟩
    · show ((((b : K))⁻¹ : K) : E) ∈ localizationAt (Statement.mapToExtension K A) p
      rw [Local.Slicing.mem_localizationAt_iff (Statement.mapToExtension K A) p hp]
      refine ⟨1, eA b, hb, ?_⟩
      rw [heA, OneMemClass.coe_one, one_div, IntermediateField.coe_inv]
  · apply Algebra.adjoin_le
    rintro _ ⟨a, b, hb, rfl⟩
    obtain ⟨a', rfl⟩ := eA.surjective a
    obtain ⟨b', rfl⟩ := eA.surjective b
    refine ⟨(a' : K) * ((b' : K))⁻¹, mul_mem (Algebra.subset_adjoin (Or.inl a'.2))
      (Algebra.subset_adjoin (Or.inr ⟨b', hb, rfl⟩)), ?_⟩
    rw [heA, heA, div_eq_mul_inv]
    show (((a' : K) * ((b' : K))⁻¹ : K) : E) = _
    rw [IntermediateField.coe_mul, IntermediateField.coe_inv]

variable {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Desingularization.LogRegularModels.Model k K} {π : Desingularization.LogRegularModels.IdealSheaf k K}

theorem spanIn_piGens_eq_on_adapted (hS : FoliationSetting K F X π) (P : StrongVGPoint K F X π) {V : Desingularization.LogRegularModels.Model k K} (hV : IsAdaptedNbhd P V)
    {A : Subalgebra k K} (hA : Desingularization.LogRegularModels.IsAffineChart A) (hAV : Desingularization.LogRegularModels.spec A ⊆ V) {R : Subalgebra k K} (hR : R ∈ Desingularization.LogRegularModels.spec A) {g : K}
    (hg : Desingularization.LogRegularModels.pullback X π R = Desingularization.LogRegularModels.spanIn R {g}) (O : Subalgebra k E) (hRO : Statement.mapToExtension K R ≤ O) :
    Desingularization.LogRegularModels.spanIn O (piGens K X π A) = Desingularization.LogRegularModels.spanIn O {((g : K) : E)} := by
  have : CharZero k := hS.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hX : Desingularization.LogRegularModels.IsNormalVariety X := hS.2.2.2.2.1
  have hπ : Desingularization.LogRegularModels.IsCoherentIdeal X π := hS.2.2.2.2.2.2.1
  have hOver : Desingularization.SemistableReduction.BirationalAlgebra.LiesOver (Desingularization.LogRegularModels.spec A) X := fun R hR => vgPoint_model_dominates_base P R (hV.1.1 (hAV hR))
  obtain ⟨S, -, hSA, -, hSgen⟩ :=
    ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms k).pull_idl hX (LocalGoodness.isOpenIn_spec_self hA) hOver hπ).1 A hA subset_rfl
  have hSpi : ∀ s ∈ S, ((s : K) : E) ∈ piGens K X π A := fun s hs =>
    ⟨s, hSA hs, fun R hR => by rw [hSgen R hR]; exact Submodule.subset_span hs, rfl⟩
  have hmemO : ∀ r : R, ((r : K) : E) ∈ O := fun r => hRO ⟨(r : K), r.2, rfl⟩
  apply Set.Subset.antisymm
  · show ((Submodule.span O (piGens K X π A) : Submodule O E) : Set E) ⊆
      (Submodule.span O {((g : K) : E)} : Set E)
    rw [SetLike.coe_subset_coe, Submodule.span_le]
    rintro x ⟨f, -, hfR, rfl⟩
    have hfg : f ∈ Desingularization.LogRegularModels.spanIn R {g} := hg ▸ hfR R hR
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (show f ∈ Submodule.span R {g} from hfg)
    refine Submodule.mem_span_singleton.2 ⟨⟨_, hmemO r⟩, ?_⟩
    rw [← hr, Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul, IntermediateField.coe_mul]
  · show ((Submodule.span O {((g : K) : E)} : Submodule O E) : Set E) ⊆
      (Submodule.span O (piGens K X π A) : Set E)
    rw [SetLike.coe_subset_coe, Submodule.span_le, Set.singleton_subset_iff]
    have hgS : g ∈ Submodule.span R S := by
      have : g ∈ Desingularization.LogRegularModels.spanIn R S := by rw [← hSgen R hR, hg]; exact Submodule.subset_span rfl
      exact this
    refine Submodule.span_induction
      (p := fun y _ => ((y : K) : E) ∈ (Submodule.span O (piGens K X π A) : Set E))
      (fun y hy => Submodule.subset_span (hSpi y hy)) ?_ ?_ ?_ hgS
    · simp
    · intro y z _ _ hy hz
      have := (Submodule.span O (piGens K X π A)).add_mem hy hz
      simpa using this
    · intro a y _ hy
      have := (Submodule.span O (piGens K X π A)).smul_mem (⟨((a : K) : E), hmemO a⟩ : O) hy
      rw [Subalgebra.smul_def] at this ⊢
      simpa using this

set_option maxHeartbeats 2000000 in

theorem isGoodStalk_of_adapted (hS : FoliationSetting K F X π) (P : StrongVGPoint K F X π) {V : Desingularization.LogRegularModels.Model k K} (hV : IsAdaptedNbhd P V)
    {A : Subalgebra k K} (hA : Desingularization.LogRegularModels.IsAffineChart A) (hAV : Desingularization.LogRegularModels.spec A ⊆ V) (Q : Ideal (kummerNormalization K (Statement.mapToExtension K A) P.roots P.rootDegree))
    (hQ : Q.IsPrime) : IsGoodStalk K F (localizationAt (kummerNormalization K (Statement.mapToExtension K A) P.roots P.rootDegree) Q) (piGens K X π A) := by
  have : CharZero k := hS.2.1
  have hAK : ∀ z ∈ Statement.mapToExtension K A, z ∈ K := mem_of_mem_toE K A
  set p : Ideal (Statement.mapToExtension K A) := Q.comap (Subalgebra.inclusion (Local.Uniformization.le_onor K (Statement.mapToExtension K A) hAK P.roots P.rootDegree)) with hpdef
  have hp : p.IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨M₀, hM₀, heq⟩ := Local.Uniformization.exists_maximal_onor_locAt_of_prime K (Statement.mapToExtension K A) hAK p hp P.roots P.rootDegree Q hQ (fun a => Iff.rfl)
  obtain ⟨R, hR, hRE⟩ := exists_point_of_prime K A p hp
  have hRV : R ∈ V := hAV hR

  have key1 : ∀ O' : Subalgebra k E, O' = Statement.mapToExtension K R → ∀ M : Ideal (kummerNormalization K O' P.roots P.rootDegree), M.IsMaximal →
      IsGoodLocalRing K F (localizationAt (kummerNormalization K O' P.roots P.rootDegree) M) P.roots := by
    rintro O' rfl
    exact hV.2.2.2.1 R hRV
  have key2 : ∀ O' : Subalgebra k E, O' = Statement.mapToExtension K R → ∀ i, P.roots i ∈ kummerNormalization K O' P.roots P.rootDegree := by
    rintro O' rfl
    exact hV.2.2.1 R hRV
  obtain ⟨g, hg0, hg⟩ := centre_principal_on_adapted P hV R hRV
  obtain ⟨a, ha, hfac⟩ := centreGenerator_eq_unit_mul_monomial K F X π hS P V hV
  have key3 : ∀ O' : Subalgebra k E, O' = Statement.mapToExtension K R → ∀ M : Ideal (kummerNormalization K O' P.roots P.rootDegree), M.IsMaximal →
      ∃ u ∈ localizationAt (kummerNormalization K O' P.roots P.rootDegree) M, u⁻¹ ∈ localizationAt (kummerNormalization K O' P.roots P.rootDegree) M ∧
        ((g : K) : E) = u * ∏ i, P.roots i ^ a i := by
    rintro O' rfl
    exact hfac R hRV g hg
  have hgood := key1 _ hRE.symm M₀ hM₀
  obtain ⟨u, huO, hui, hgu⟩ := key3 _ hRE.symm M₀ hM₀
  rw [heq] at hgood huO hui
  have hnO : ∀ i, P.roots i ∈ localizationAt (kummerNormalization K (Statement.mapToExtension K A) P.roots P.rootDegree) Q := by
    intro i
    rw [← heq]
    exact Local.Slicing.le_localizationAt _ M₀ hM₀.isPrime (key2 _ hRE.symm i)
  have hRO : Statement.mapToExtension K R ≤ localizationAt (kummerNormalization K (Statement.mapToExtension K A) P.roots P.rootDegree) Q := by
    rw [← heq, hRE]
    exact (Local.Uniformization.le_onor K _ (Local.Uniformization.locAt_subset_field K (Statement.mapToExtension K A) hAK p) P.roots P.rootDegree).trans
      (Local.Slicing.le_localizationAt _ M₀ hM₀.isPrime)
  have hP := spanIn_piGens_eq_on_adapted hS P hV hA hAV hR hg _ hRO
  obtain ⟨hreg, nb, hnb, hbd, hgg⟩ := hgood
  have hgE0 : ((g : K) : E) ≠ 0 := fun h0 => hg0 (by exact_mod_cast h0)
  have hT := tsharp_eq_tto_of_monomial_centre K F (localizationAt (kummerNormalization K (Statement.mapToExtension K A) P.roots P.rootDegree) Q) P.roots hnO nb hnb hbd (piGens K X π A)
    ((g : K) : E) u hgE0 huO hui a ha hgu hP
  obtain ⟨hlr, hfree, hfin, hsg⟩ := hgg
  refine ⟨hreg, ?_, ?_, ?_⟩
  · rw [hT]; exact hfree
  · rw [hT]; exact hfin
  · rw [hT]; exact hsg

variable (K F X π)

set_option maxHeartbeats 1000000 in

theorem adaptedChartsLocallyGood : AdaptedChartsLocallyGood K F X π := by
  intro hS P V hV A hA hAV Q hQ
  have : CharZero k := hS.2.1
  have : IsAlgClosed k := hS.1
  have : IsAlgClosed E := hS.2.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hadm := isAdmissibleCover_of_adapted hS P V hV A hA hAV
  obtain ⟨-, hK, hfg, hle, hKC, hPA⟩ := admissibleCover_properties hS (identityEtaleNbhd hA hAV) hadm
  have hPC : piGens K X π A ⊆ InvariantIdeals.normalizationIn (Statement.mapToExtension K A) (kummerExtension K P.roots P.rootDegree) := hPA.trans hle
  exact exists_away_locallyGoodOn_of_isGoodStalk K F hK (InvariantIdeals.normalizationIn (Statement.mapToExtension K A) (kummerExtension K P.roots P.rootDegree)) hfg hKC hPC
    (fun Q' hQ' => isGoodStalk_of_adapted hS P hV hA hAV Q' hQ') Q hQ

theorem adaptedChartsNormalisationGood : AdaptedChartsNormalisationGood K F X π :=
  adaptedChartsNormalisationGood_of_locallyGood K F X π (adaptedChartsLocallyGood K F X π)

theorem adaptedPreGood : AdaptedNbhdIsPreGood K F X π :=
  adaptedPreGood_of_adaptedChartsNormalisationGood K F X π (adaptedChartsNormalisationGood K F X π)

end Foliation.AllRanks.Global.EtaleSpreading
