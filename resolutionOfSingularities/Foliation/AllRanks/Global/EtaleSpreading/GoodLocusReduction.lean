import Foliation.AllRanks.Global.EtaleSpreading.AdaptedNeighbourhoodExistence
import Foliation.AllRanks.Global.EtaleSpreading.CentreIsUnionOfDataZeros
import Foliation.AllRanks.Local.Uniformization.EveryValuation
import Foliation.AllRanks.Local.Uniformization.WeakVGSpreading
import Foliation.AllRanks.Global.LocalGoodness.GoodStarCongruence

universe u

namespace Foliation.AllRanks.Global.EtaleSpreading

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.RationalCharts Curves.GlobalStep LocalGoodness Classical

section Abstract

theorem logDer_comp_surjective {k O : Type*} [Field k] [CommRing O] [Algebra k O] {ι ι' : Type*} (x : ι → O)
    (e : ι' → ι) (he : Function.Surjective e) :
    CodimOne.PowerSeries.logDerivations k O (x ∘ e) = CodimOne.PowerSeries.logDerivations k O x := by
  ext D
  change (∀ j, D (x (e j)) ∈ Ideal.span {x (e j)}) ↔ ∀ i, D (x i) ∈ Ideal.span {x i}
  exact ⟨fun h i => by obtain ⟨j, rfl⟩ := he i; exact h j, fun h j => h (e j)⟩

theorem isPartOfRegularSystem_comp_equiv_iff {O : Type*} [CommRing O] [IsLocalRing O] {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (nb : ι → O) (e : ι' ≃ ι) : CodimOne.Local.Statement.IsPartOfRegularSystem (nb ∘ e) ↔ CodimOne.Local.Statement.IsPartOfRegularSystem nb := by
  unfold CodimOne.Local.Statement.IsPartOfRegularSystem
  rw [Set.range_comp, e.range_eq_univ, Set.image_univ, Fintype.card_congr e]

theorem exists_basicOpen_of_good_over_prime {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] [Algebra.IsIntegral A B]
    (Good : Ideal B → Prop) (p : Ideal A) [p.IsPrime]
    (hopen : ∀ Q : Ideal B, Q.IsPrime → Q.comap (algebraMap A B) = p → Good Q →
      ∃ f : B, f ∉ Q ∧ ∀ Q' : Ideal B, Q'.IsPrime → f ∉ Q' → Good Q')
    (hgood : ∀ Q : Ideal B, Q.IsPrime → Q.comap (algebraMap A B) = p → Good Q) :
    ∃ s : A, s ∉ p ∧ ∀ Q : Ideal B, Q.IsPrime → algebraMap A B s ∉ Q → Good Q := by
  let Fs : Set B := {f | ∀ Q' : Ideal B, Q'.IsPrime → f ∉ Q' → Good Q'}
  by_cases h : (Ideal.span Fs).comap (algebraMap A B) ≤ p
  · exfalso
    obtain ⟨Q, hIQ, hQ, hQp⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p (Ideal.span Fs) h
    obtain ⟨f, hfQ, hf⟩ := hopen Q hQ hQp (hgood Q hQ hQp)
    exact hfQ (hIQ (Ideal.subset_span hf))
  · obtain ⟨s, hsI, hsp⟩ := SetLike.not_le_iff_exists.1 h
    refine ⟨s, hsp, fun Q hQ hsQ => ?_⟩
    by_contra hne
    have hsub : Fs ⊆ Q := fun f hf => by
      by_contra hfQ
      exact hne (hf Q hQ hfQ)
    exact hsQ ((Ideal.span_le.2 hsub) (Ideal.mem_comap.1 hsI))

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem ggAt_comp_surjective_iff (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (O : Subalgebra k E)
    {ι ι' : Type*} (x : ι → O) (e : ι' → ι) (he : Function.Surjective e) :
    IsFreeStronglyGoodAt K F O (x ∘ e) ↔ IsFreeStronglyGoodAt K F O x := by
  unfold IsFreeStronglyGoodAt logFoliationOn
  rw [logDer_comp_surjective x e he]

def IsGoodLocalRing (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (S : Subalgebra k E) {r' : ℕ}
    (n : Fin r' → E) : Prop :=
  ∃ _ : IsRegularLocalRing S, ∃ nb : {i : Fin r' // (n i)⁻¹ ∉ S} → S,
    (∀ i, (nb i : E) = n i) ∧ CodimOne.Local.Statement.IsPartOfRegularSystem nb ∧ IsFreeStronglyGoodAt K F S nb

def GoodLocusOpen : Prop :=
  ∀ (k E : Type u) [Field k] [CharZero k] [IsAlgClosed k] [Field E] [Algebra k E] (K : IntermediateField k E),
    IsAlgClosed E → Algebra.IsAlgebraic K E → ∀ F : Submodule K (Derivation k K K), (∀ X ∈ F, ∀ Y ∈ F, ⁅X, Y⁆ ∈ F) →
    ∀ B : Subalgebra k E, B.FG → (∀ z ∈ K, ∃ a ∈ B, ∃ b ∈ B, b ≠ 0 ∧ z = a / b) →
    ∀ (r : ℕ) (n : Fin r → E), (∀ i, n i ∈ B) →
    ∀ P : Ideal B, P.IsPrime → IsGoodLocalRing K F (Statement.RationalCharts.localizationAt B P) n →
      ∃ f : B, f ∉ P ∧ ∀ Q : Ideal B, Q.IsPrime → f ∉ Q → IsGoodLocalRing K F (Statement.RationalCharts.localizationAt B Q) n

theorem normalisationGoodAt_iff {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} (R : Subalgebra k K) {r' : ℕ}
    (n : Fin r' → E) (m : ℕ) :
    NormalisationGoodAt K F R n m ↔ ∀ M : Ideal (kummerNormalization K (Statement.mapToExtension K R) n m), M.IsMaximal →
      IsGoodLocalRing K F (Statement.RationalCharts.localizationAt (kummerNormalization K (Statement.mapToExtension K R) n m) M) n := Iff.rfl

theorem normalisationGoodAt_of_eq {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {R : Subalgebra k K}
    {O : Subalgebra k E} (hO : O = Statement.mapToExtension K R) {r' : ℕ} {n : Fin r' → E} {m : ℕ}
    (h : ∀ M : Ideal (kummerNormalization K O n m), M.IsMaximal → IsGoodLocalRing K F (Statement.RationalCharts.localizationAt (kummerNormalization K O n m) M) n) :
    NormalisationGoodAt K F R n m := by
  subst hO; exact h

theorem isGoodLocalRing_of_isWeaklyVeryGood (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (O : Subalgebra k E)
    {r' : ℕ} (G n : Fin r' → E) (m : ℕ) (hn0 : ∀ i, n i ≠ 0) (h : IsWeaklyVeryGood K F O G n m)
    (M : Ideal (kummerNormalization K O n m)) (hM : M.IsMaximal) : IsGoodLocalRing K F (Statement.RationalCharts.localizationAt (kummerNormalization K O n m) M) n := by
  obtain ⟨⟨-, -, -, hW⟩, hGG⟩ := h
  obtain ⟨hreg, nb, hnb, hbd⟩ := hW M hM
  obtain ⟨nb', hnb', hgg⟩ := hGG M hM
  have hnbe : nb' = nb := funext fun i => Subtype.ext ((hnb' i).trans (hnb i).symm)
  have hmax : ∀ i, nb i ∈ IsLocalRing.maximalIdeal (Statement.RationalCharts.localizationAt (kummerNormalization K O n m) M) := by
    intro i
    obtain ⟨e, nl, hspan, -⟩ := hbd
    rw [← hspan]
    exact Ideal.subset_span (Or.inl ⟨i, rfl⟩)
  have hall : ∀ i, (n i)⁻¹ ∉ Statement.RationalCharts.localizationAt (kummerNormalization K O n m) M := by
    intro i hi
    apply (IsLocalRing.mem_maximalIdeal _).1 (hmax i)
    refine IsUnit.of_mul_eq_one (⟨(n i)⁻¹, hi⟩ : Statement.RationalCharts.localizationAt (kummerNormalization K O n m) M) (Subtype.ext ?_)
    show (nb i : E) * (n i)⁻¹ = 1
    rw [hnb i, mul_inv_cancel₀ (hn0 i)]
  let e : {i : Fin r' // (n i)⁻¹ ∉ Statement.RationalCharts.localizationAt (kummerNormalization K O n m) M} ≃ Fin r' := Equiv.subtypeUnivEquiv hall
  refine ⟨hreg, nb ∘ e, fun i => hnb _, (isPartOfRegularSystem_comp_equiv_iff nb e).2 hbd, ?_⟩
  exact (ggAt_comp_surjective_iff K F _ nb e e.surjective).2 (hnbe ▸ hgg)

end Abstract

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K}

theorem toE_eq_locAt_of_mem_spec [CharZero k] [Desingularization.PerfectBaseField k] {A R : Subalgebra k K} (hR : R ∈ spec A) :
    ∃ h : A ≤ R, ∃ q : Ideal (Statement.mapToExtension K A), q.IsPrime ∧ (∀ x, x ∈ q ↔ ¬ IsUnitIn R (Local.Uniformization.inclusionToOverring h x)) ∧
      Statement.RationalCharts.localizationAt (Statement.mapToExtension K A) q = Statement.mapToExtension K R := by
  have hloc : IsLocalizationOf A R := ((ChartProperties.subalgebraSpectrumProperties k).spec_iff.mp hR).2
  haveI : IsLocalRing R := (ChartProperties.subalgebraSpectrumProperties k).loc_iff.mp ((ChartProperties.subalgebraSpectrumProperties k).spec_iff.mp hR).1
  have hpm : ∀ x, x ∈ (IsLocalRing.maximalIdeal R).comap (Local.Uniformization.inclusionToOverring hloc.1).toRingHom ↔
      ¬ IsUnitIn R (Local.Uniformization.inclusionToOverring hloc.1 x) := by
    intro x
    rw [(ChartProperties.subalgebraSpectrumProperties k).isU_iff]
    exact IsLocalRing.mem_maximalIdeal _
  exact ⟨hloc.1, _, Ideal.comap_isPrime _ _, hpm, Local.Uniformization.locAt_toE hloc _ (Ideal.comap_isPrime _ _) hpm⟩

variable (K F X π)

set_option maxHeartbeats 1000000 in

theorem normalisationGoodSpreads_of_goodLocusOpen (hG : GoodLocusOpen.{u}) : NormalisationGoodSpreads K F X π := by
  intro hS P
  haveI : IsAlgClosed k := hS.1
  haveI : CharZero k := hS.2.1
  haveI : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hEc : IsAlgClosed E := hS.2.2.1
  have hAlg : Algebra.IsAlgebraic K E := hS.2.2.2.1
  have hinv : ∀ Y ∈ F, ∀ Z ∈ F, ⁅Y, Z⁆ ∈ F := hS.2.2.2.2.2.2.2.2.2.2.2.1
  have hm : 0 < P.rootDegree := P.isStronglyVeryGood_roots.1.1.1
  have hGn : ∀ i, P.roots i ^ P.rootDegree = toEFamily P.equations i := fun i => P.isStronglyVeryGood_roots.1.1.2.2.1 i
  have hGy : ∀ i, P.equations i ∈ P.point := by
    intro i
    obtain ⟨c, hc, hce⟩ := Subalgebra.mem_map.mp (P.isStronglyVeryGood_roots.1.1.2.1 i)
    have : c = P.equations i := Subtype.ext hce
    exact this ▸ hc

  obtain ⟨A₀, hA₀, hyA₀, hA₀W⟩ := (ChartProperties.normalVarietyProperties k).pt P.isNormalVariety P.point_mem
  obtain ⟨f, hfA, hfu, hT⟩ := (ChartProperties.subalgebraSpectrumProperties k).spread hyA₀ (Set.finite_range P.equations)
    (by rintro _ ⟨i, rfl⟩; exact hGy i)
  obtain ⟨hA, hspA⟩ := (ChartProperties.subalgebraSpectrumProperties k).away_chart hA₀ hfA hfu.2.1
  have hyA : P.point ∈ spec (away A₀ f) := by rw [hspA]; exact ⟨hyA₀, hfu⟩
  have hAW : spec (away A₀ f) ⊆ P.model := by rw [hspA]; exact fun R hR => hA₀W hR.1
  have hGA : ∀ i, P.equations i ∈ away A₀ f := fun i => hT ⟨i, rfl⟩

  obtain ⟨-, hAfrac, -, -⟩ := (ChartProperties.subalgebraSpectrumProperties k).chart hA
  have hAK : ∀ z ∈ Statement.mapToExtension K (away A₀ f), z ∈ K := mem_of_mem_toE K (away A₀ f)
  haveI : IsNoetherianRing (Statement.mapToExtension K (away A₀ f)) := by
    haveI := ((ChartProperties.subalgebraSpectrumProperties k).chart hA).1
    exact isNoetherianRing_of_ringEquiv _
      (Subalgebra.equivMapOfInjective (away A₀ f) K.val Subtype.val_injective).toRingEquiv
  haveI : IsIntegrallyClosed (Statement.mapToExtension K (away A₀ f)) := isIntegrallyClosed_toE hA
  have hAEfg : (Statement.mapToExtension K (away A₀ f)).FG := hA.1.map _
  have hfracA : ∀ z ∈ K, ∃ a ∈ Statement.mapToExtension K (away A₀ f), ∃ b ∈ Statement.mapToExtension K (away A₀ f), b ≠ 0 ∧ z = a / b := by
    intro z hz
    obtain ⟨a, ha, b, hb, hb0, hab⟩ := hA.2.1 ⟨z, hz⟩
    refine ⟨(a : E), Subalgebra.mem_map.mpr ⟨a, ha, rfl⟩, (b : E), Subalgebra.mem_map.mpr ⟨b, hb, rfl⟩, ?_, ?_⟩
    · intro h0; apply hb0; exact_mod_cast h0
    · have := congrArg (fun t : K => (t : E)) hab
      simpa using this

  obtain ⟨hAy, p, hp, hpm, hyE⟩ := toE_eq_locAt_of_mem_spec (K := K) hyA
  haveI := hp

  have hAB : Statement.mapToExtension K (away A₀ f) ≤ kummerNormalization K (Statement.mapToExtension K (away A₀ f)) P.roots P.rootDegree :=
    Local.Uniformization.le_onor K _ hAK P.roots P.rootDegree
  letI : Algebra (Statement.mapToExtension K (away A₀ f)) (kummerNormalization K (Statement.mapToExtension K (away A₀ f)) P.roots P.rootDegree) :=
    (Subalgebra.inclusion hAB).toRingHom.toAlgebra
  haveI : Algebra.IsIntegral (Statement.mapToExtension K (away A₀ f)) (kummerNormalization K (Statement.mapToExtension K (away A₀ f)) P.roots P.rootDegree) :=
    Local.Uniformization.onor_isIntegral K _ P.roots P.rootDegree hAB
  have hnK : ∀ i, IsIntegral K (P.roots i) := fun i => by
    refine IsIntegral.of_pow hm ?_
    rw [hGn i]
    exact isIntegral_algebraMap (R := K) (A := E) (x := P.equations i)
  haveI hfin : Module.Finite (Statement.mapToExtension K (away A₀ f)) (kummerNormalization K (Statement.mapToExtension K (away A₀ f)) P.roots P.rootDegree) :=
    Local.Assembly.onor_moduleFinite K _ (fun z hz => hAK z hz) hfracA P.roots P.rootDegree hm hnK hAB
  haveI : IsScalarTower k (Statement.mapToExtension K (away A₀ f)) (kummerNormalization K (Statement.mapToExtension K (away A₀ f)) P.roots P.rootDegree) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI hftA : Algebra.FiniteType k (Statement.mapToExtension K (away A₀ f)) := (Subalgebra.fg_iff_finiteType _).mp hAEfg
  have hBfg : (kummerNormalization K (Statement.mapToExtension K (away A₀ f)) P.roots P.rootDegree).FG := by
    have : Algebra.FiniteType (Statement.mapToExtension K (away A₀ f)) (kummerNormalization K (Statement.mapToExtension K (away A₀ f)) P.roots P.rootDegree) := inferInstance
    exact (Subalgebra.fg_iff_finiteType _).2 (Algebra.FiniteType.trans (R := k) (S := Statement.mapToExtension K (away A₀ f)) hftA this)
  have hfracB : ∀ z ∈ K, ∃ a ∈ kummerNormalization K (Statement.mapToExtension K (away A₀ f)) P.roots P.rootDegree, ∃ b ∈ kummerNormalization K (Statement.mapToExtension K (away A₀ f)) P.roots P.rootDegree,
      b ≠ 0 ∧ z = a / b := by
    intro z hz
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hfracA z hz
    exact ⟨a, hAB ha, b, hAB hb, hb0, rfl⟩
  have hnB : ∀ i, P.roots i ∈ kummerNormalization K (Statement.mapToExtension K (away A₀ f)) P.roots P.rootDegree := fun i => by
    have hpow : P.roots i ^ P.rootDegree ∈ Statement.mapToExtension K (away A₀ f) := by
      rw [hGn]; exact Subalgebra.mem_map.mpr ⟨P.equations i, hGA i, rfl⟩
    exact ⟨isIntegral_of_pow_mem hm hpow, Local.Uniformization.n_mem_kprime K P.roots P.rootDegree i⟩

  have hvgp : IsWeaklyVeryGood K F (Statement.RationalCharts.localizationAt (Statement.mapToExtension K (away A₀ f)) p) (toEFamily P.equations) P.roots P.rootDegree := by
    rw [hyE]; exact P.isStronglyVeryGood_roots.1
  have hgood : ∀ Q : Ideal (kummerNormalization K (Statement.mapToExtension K (away A₀ f)) P.roots P.rootDegree), Q.IsPrime →
      Q.comap (algebraMap (Statement.mapToExtension K (away A₀ f)) (kummerNormalization K (Statement.mapToExtension K (away A₀ f)) P.roots P.rootDegree)) = p →
      IsGoodLocalRing K F (Statement.RationalCharts.localizationAt (kummerNormalization K (Statement.mapToExtension K (away A₀ f)) P.roots P.rootDegree) Q) P.roots := by
    intro Q hQ hQp
    have hQp' : ∀ a : Statement.mapToExtension K (away A₀ f), (⟨a, hAB a.2⟩ : kummerNormalization K (Statement.mapToExtension K (away A₀ f)) P.roots P.rootDegree) ∈ Q ↔ a ∈ p :=
      fun a => by rw [← hQp]; exact Iff.rfl
    obtain ⟨M₀, hM₀, heq⟩ := Local.Uniformization.exists_maximal_onor_locAt_of_prime K _ hAK p hp P.roots P.rootDegree Q hQ hQp'
    rw [← heq]
    exact isGoodLocalRing_of_isWeaklyVeryGood K F _ (toEFamily P.equations) P.roots P.rootDegree (vgPoint_root_ne_zero P) hvgp M₀ hM₀
  obtain ⟨s, hsp, hs⟩ := exists_basicOpen_of_good_over_prime (fun Q => IsGoodLocalRing K F (Statement.RationalCharts.localizationAt (kummerNormalization K (Statement.mapToExtension K (away A₀ f)) P.roots P.rootDegree) Q) P.roots)
    p (fun Q hQ hQp hQg => hG k E K hEc hAlg F hinv _ hBfg hfracB P.numEquations P.roots hnB Q hQ hQg) hgood

  obtain ⟨s₀, hs₀A, hs₀e⟩ := Subalgebra.mem_map.mp s.2
  have hs₀R : ∀ {R : Subalgebra k K} (h : away A₀ f ≤ R), ((Local.Uniformization.inclusionToOverring h s : R) : K) = s₀ :=
    fun h => Subtype.ext ((Local.Uniformization.inclusionToOverring_coe h s).trans hs₀e.symm)
  have hsu : IsUnitIn P.point s₀ := by
    have := not_not.mp ((hpm s).not.mp hsp)
    rwa [hs₀R hAy] at this
  obtain ⟨hN, hspN⟩ := (ChartProperties.subalgebraSpectrumProperties k).away_chart hA hs₀A hsu.2.1
  have hNA : spec (away (away A₀ f) s₀) ⊆ spec (away A₀ f) := by rw [hspN]; exact fun R hR => hR.1
  refine ⟨spec (away (away A₀ f) s₀), ⟨fun R hR => hAW (hNA hR), fun R hR => ⟨_, hN, hR, subset_rfl⟩⟩,
    by rw [hspN]; exact ⟨hyA, hsu⟩, ?_⟩
  intro R hR
  have hRs : IsUnitIn R s₀ := by rw [hspN] at hR; exact hR.2
  obtain ⟨hAR, q, hq, hqm, hqE⟩ := toE_eq_locAt_of_mem_spec (K := K) (hNA hR)
  have hsq : s ∉ q := by
    rw [hqm s, not_not, hs₀R hAR]; exact hRs
  refine normalisationGoodAt_of_eq hqE (fun M hM => ?_)
  haveI := hM.isPrime
  rw [Local.Uniformization.locAt_onor_locAt_eq K _ hAK q hq P.roots P.rootDegree M]
  exact hs _ (Ideal.comap_isPrime _ _)
    (Local.Uniformization.not_mem_of_ne_top_of_not_mem_prime K _ hAK q hq P.roots P.rootDegree M hM.ne_top s hsq)

end Foliation.AllRanks.Global.EtaleSpreading
