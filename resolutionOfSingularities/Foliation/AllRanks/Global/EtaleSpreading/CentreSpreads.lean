import Foliation.AllRanks.Global.EtaleSpreading.CentreQuotientUnit
import Foliation.AllRanks.Local.Uniformization.EveryValuation

universe u

namespace Foliation.AllRanks.Global.EtaleSpreading

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.RationalCharts Curves.GlobalStep LocalGoodness Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K}

theorem onor_mono {O O' : Subalgebra k E} (hle : O ≤ O') {r : ℕ} (n : Fin r → E) (m : ℕ) :
    kummerNormalization K O n m ≤ kummerNormalization K O' n m := by
  intro z hz
  refine ⟨?_, hz.2⟩
  letI : Algebra O O' := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  haveI : IsScalarTower O O' E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h : IsIntegral O z := hz.1
  exact h.tower_top

theorem inv_not_mem_locAt_of_mem_prime (O : Subalgebra k E) (M : Ideal O) (hM : M.IsPrime) (x : O) (hx : x ∈ M)
    (hx0 : (x : E) ≠ 0) : (x : E)⁻¹ ∉ Statement.RationalCharts.localizationAt O M := by
  intro h
  obtain ⟨a, b, hb, he⟩ := (Local.Slicing.mem_localizationAt_iff O M hM _).1 h
  have hb0 : (b : E) ≠ 0 := fun h0 => hb (by rw [show b = 0 from Subtype.ext h0]; exact M.zero_mem)
  have h2 : (x : E)⁻¹ * b = a := by rw [he, div_mul_cancel₀ _ hb0]
  have h3 : (b : E) = x * a := by rw [← h2, ← mul_assoc, mul_inv_cancel₀ hx0, one_mul]
  have h4 : b = x * a := Subtype.ext (by rw [h3]; rfl)
  exact hb (h4 ▸ M.mul_mem_right a hx)

variable (K F X π)

set_option maxHeartbeats 1000000 in
theorem centreIsRootZerosSpreads : CentreIsRootZerosSpreads K F X π := by
  intro hS P
  have : IsAlgClosed k := hS.1
  have : CharZero k := hS.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hX : IsNormalVariety X := hS.2.2.2.2.1
  have hπ : IsCoherentIdeal X π := hS.2.2.2.2.2.2.1
  have hWv := P.isNormalVariety
  have hWX : LiesOver P.model X := over_of_isNormalizedBlowupModel hX P.isNormalizedBlowupModel
  have hP : IsCoherentIdeal P.model (pullback X π) := ((ChartProperties.idealSheafAxioms k).pull_idl hX (Seeing.isOpenIn_self hWv) hWX hπ).1
  have hm : 0 < P.rootDegree := P.isStronglyVeryGood_roots.1.1.1
  have hGn : ∀ i, P.roots i ^ P.rootDegree = toEFamily P.equations i := fun i => P.isStronglyVeryGood_roots.1.1.2.2.1 i
  have hGy : ∀ i, P.equations i ∈ P.point := by
    intro i
    obtain ⟨c, hc, hce⟩ := Subalgebra.mem_map.mp (P.isStronglyVeryGood_roots.1.1.2.1 i)
    have : c = P.equations i := Subtype.ext hce
    exact this ▸ hc
  have hfπ0 : P.fπ ≠ 0 := by
    intro hf0
    obtain ⟨J, -, -, -, hprinc⟩ := P.isNormalizedBlowupModel
    obtain ⟨g, hg0, hg⟩ := hprinc P.point P.point_mem
    have hgm : g ∈ spanIn P.point {g} := Submodule.subset_span (Set.mem_singleton g)
    rw [← hg, P.hfπ, hf0] at hgm
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hgm
    rw [smul_zero] at hc
    exact hg0 hc.symm
  obtain ⟨A₀, hA₀, hyA, hAW⟩ := (ChartProperties.normalVarietyProperties k).pt hWv P.point_mem
  obtain ⟨S, hSfin, hSA, -, hSgen⟩ := hP A₀ hA₀ hAW
  have hfy : Submodule.span P.point {P.fπ} = Submodule.span P.point S := by
    have := P.hfπ.symm.trans (hSgen P.point hyA)
    exact SetLike.coe_injective this

  have hc : ∀ s : S, ∃ c : K, c ∈ P.point ∧ (s : K) = c * P.fπ := by
    intro s
    have hs : (s : K) ∈ Submodule.span P.point {P.fπ} := hfy ▸ Submodule.subset_span s.2
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hs
    exact ⟨c, c.2, by rw [← hc]; rfl⟩
  choose c hcy hcs using hc

  have hfS : P.fπ ∈ Submodule.span P.point S := hfy ▸ Submodule.subset_span (Set.mem_singleton _)
  obtain ⟨nd, d, gs, hd⟩ := Submodule.mem_span_set'.mp hfS

  obtain ⟨a, ha, hgO, hgiO⟩ := centreQuotient_isUnit_onor P
  set g : E := (P.fπ : E) / ∏ i, P.roots i ^ a i with hgdef
  have hloc : IsLocalizationOf A₀ P.point := ((ChartProperties.subalgebraSpectrumProperties k).spec_iff.mp hyA).2
  haveI : IsLocalRing P.point := (ChartProperties.subalgebraSpectrumProperties k).loc_iff.mp ((ChartProperties.subalgebraSpectrumProperties k).spec_iff.mp hyA).1
  let p : Ideal (Statement.mapToExtension K A₀) := (IsLocalRing.maximalIdeal P.point).comap (Local.Uniformization.inclusionToOverring hloc.1).toRingHom
  have hp : p.IsPrime := Ideal.comap_isPrime _ _
  have hpm : ∀ x, x ∈ p ↔ ¬ IsUnitIn P.point (Local.Uniformization.inclusionToOverring hloc.1 x) := by
    intro x
    rw [(ChartProperties.subalgebraSpectrumProperties k).isU_iff]
    exact IsLocalRing.mem_maximalIdeal _
  have hyE : Statement.RationalCharts.localizationAt (Statement.mapToExtension K A₀) p = Statement.mapToExtension K P.point := Local.Uniformization.locAt_toE hloc p hp hpm
  have hAK : ∀ z ∈ Statement.mapToExtension K A₀, z ∈ K := mem_of_mem_toE K A₀
  have hgO' : g ∈ kummerNormalization K (Statement.RationalCharts.localizationAt (Statement.mapToExtension K A₀) p) P.roots P.rootDegree := by rw [hyE]; exact hgO
  have hgiO' : g⁻¹ ∈ kummerNormalization K (Statement.RationalCharts.localizationAt (Statement.mapToExtension K A₀) p) P.roots P.rootDegree := by rw [hyE]; exact hgiO
  obtain ⟨b, hb, s, hsp, hgb⟩ := Local.Uniformization.exists_den_of_mem_onor_locAt K (Statement.mapToExtension K A₀) hAK p hp P.roots P.rootDegree _ hgO'
  obtain ⟨b', hb', s', hsp', hgb'⟩ := Local.Uniformization.exists_den_of_mem_onor_locAt K (Statement.mapToExtension K A₀) hAK p hp P.roots P.rootDegree _ hgiO'
  have hus : IsUnitIn P.point (Local.Uniformization.inclusionToOverring hloc.1 s) := not_not.mp ((hpm s).not.mp hsp)
  have hus' : IsUnitIn P.point (Local.Uniformization.inclusionToOverring hloc.1 s') := not_not.mp ((hpm s').not.mp hsp')
  set s₀ : K := (Local.Uniformization.inclusionToOverring hloc.1 s : K) with hs₀
  set s₀' : K := (Local.Uniformization.inclusionToOverring hloc.1 s' : K) with hs₀'
  have hs₀E : ((s₀ : K) : E) = s := Local.Uniformization.inclusionToOverring_coe _ _
  have hs₀E' : ((s₀' : K) : E) = s' := Local.Uniformization.inclusionToOverring_coe _ _

  have hfy' : P.fπ ∈ P.point := by
    obtain ⟨hsub, -, -⟩ := (ChartProperties.idealSheafAxioms k).at_pt (Seeing.isOpenIn_self hWv) hP P.point_mem
    apply hsub
    rw [P.hfπ]
    exact Submodule.subset_span (Set.mem_singleton _)
  haveI := hSfin.to_subtype
  let T : Set K := Set.range c ∪ Set.range (fun j => (d j : K)) ∪ {P.fπ, s₀⁻¹, s₀'⁻¹} ∪ Set.range P.equations
  have hTfin : T.Finite :=
    (((Set.finite_range c).union (Set.finite_range _)).union (by simp)).union (Set.finite_range _)
  have hTy : T ⊆ P.point := by
    intro x hx
    simp only [T, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range] at hx
    rcases hx with ((⟨t, rfl⟩ | ⟨j, rfl⟩) | rfl | rfl | rfl) | ⟨i, rfl⟩
    · exact hcy t
    · exact (d j).2
    · exact hfy'
    · exact hus.2.2
    · exact hus'.2.2
    · exact hGy i
  obtain ⟨h₀, hh₀A, hh₀u, hT⟩ := (ChartProperties.subalgebraSpectrumProperties k).spread hyA hTfin hTy
  obtain ⟨hch, hsp0⟩ := (ChartProperties.subalgebraSpectrumProperties k).away_chart hA₀ hh₀A hh₀u.2.1
  have hsub : spec (away A₀ h₀) ⊆ spec A₀ := by rw [hsp0]; exact fun R hR => hR.1
  refine ⟨spec (away A₀ h₀), ⟨fun R hR => hAW (hsub hR), fun R hR => ⟨away A₀ h₀, hch, hR, subset_rfl⟩⟩,
    by rw [hsp0]; exact ⟨hyA, hh₀u⟩, ?_⟩
  intro R hR M hM
  have hRA : R ∈ spec A₀ := hsub hR
  have hle : away A₀ h₀ ≤ R := by
    obtain ⟨q, -, rfl⟩ := hR; exact fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hA₀le : A₀ ≤ away A₀ h₀ := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hTR : ∀ x ∈ T, x ∈ R := fun x hx => hle (hT hx)
  have hmemE : ∀ {x : K}, x ∈ R → (x : E) ∈ Statement.mapToExtension K R := fun {x} hx => Subalgebra.mem_map.mpr ⟨x, hx, rfl⟩
  have hfR : P.fπ ∈ R := hTR _ (by simp [T])
  have hspanR : Submodule.span R S = Submodule.span R {P.fπ} := by
    apply le_antisymm
    · rw [Submodule.span_le]
      intro x hx
      have hcx := hcs ⟨x, hx⟩
      have hcR : c ⟨x, hx⟩ ∈ R := hTR _ (by simp [T])
      have := Submodule.smul_mem (Submodule.span R {P.fπ}) (⟨c ⟨x, hx⟩, hcR⟩ : R)
        (Submodule.subset_span (Set.mem_singleton P.fπ))
      rw [Subalgebra.smul_def] at this
      rw [SetLike.mem_coe, show x = c ⟨x, hx⟩ * P.fπ from hcx]
      exact this
    · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, ← hd]
      refine Submodule.sum_mem _ (fun j _ => ?_)
      have hdR : (d j : K) ∈ R := hTR _ (by simp [T])
      have := Submodule.smul_mem (Submodule.span R S) (⟨d j, hdR⟩ : R) (Submodule.subset_span (gs j).2)
      rw [Subalgebra.smul_def] at this
      rw [Subalgebra.smul_def]
      exact this
  have hpiR : pullback X π R = spanIn R {P.fπ} := by
    rw [hSgen R hRA]; unfold spanIn; rw [hspanR]
  have hOle : kummerNormalization K (Statement.mapToExtension K A₀) P.roots P.rootDegree ≤ kummerNormalization K (Statement.mapToExtension K R) P.roots P.rootDegree :=
    onor_mono (Subalgebra.map_mono (hA₀le.trans hle)) _ _
  have hRle : Statement.mapToExtension K R ≤ kummerNormalization K (Statement.mapToExtension K R) P.roots P.rootDegree := Local.Uniformization.le_onor K _ (mem_of_mem_toE K R) _ _
  have hsinv : (s : E)⁻¹ ∈ Statement.mapToExtension K R := by
    rw [← hs₀E, ← IntermediateField.coe_inv]; exact hmemE (hTR _ (by simp [T]))
  have hsinv' : (s' : E)⁻¹ ∈ Statement.mapToExtension K R := by
    rw [← hs₀E', ← IntermediateField.coe_inv]; exact hmemE (hTR _ (by simp [T]))
  have hgR : g ∈ kummerNormalization K (Statement.mapToExtension K R) P.roots P.rootDegree := by
    rw [hgb, div_eq_mul_inv]; exact Subalgebra.mul_mem _ (hOle hb) (hRle hsinv)
  have hgiR : g⁻¹ ∈ kummerNormalization K (Statement.mapToExtension K R) P.roots P.rootDegree := by
    rw [hgb', div_eq_mul_inv]; exact Subalgebra.mul_mem _ (hOle hb') (hRle hsinv')
  have hOO' := le_locAt_maximal (kummerNormalization K (Statement.mapToExtension K R) P.roots P.rootDegree) hM
  have hnO : ∀ i, P.roots i ∈ kummerNormalization K (Statement.mapToExtension K R) P.roots P.rootDegree := fun i =>
    ⟨isIntegral_of_pow_mem hm (by
      rw [hGn]
      exact hmemE (hTR (P.equations i) (Set.mem_union_right _ (Set.mem_range_self i)))),
      Local.Uniformization.n_mem_kprime K P.roots P.rootDegree i⟩
  have hprod0 : (∏ i, P.roots i ^ a i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (vgPoint_root_ne_zero P i))
  have hfeq : (P.fπ : E) = g * ∏ i, P.roots i ^ a i := by rw [hgdef, div_mul_cancel₀ _ hprod0]
  have hfπE0 : (P.fπ : E) ≠ 0 := fun h => hfπ0 (by exact_mod_cast h)
  have hg0 : g ≠ 0 := div_ne_zero hfπE0 hprod0
  constructor
  · rintro ⟨i, hi⟩ h1
    rw [hpiR] at h1
    obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.mp h1
    have hu' : ((u : K) : E) * (P.fπ : E) = 1 := by
      rw [Subalgebra.smul_def] at hu; exact_mod_cast hu
    have hfinv : (P.fπ : E)⁻¹ ∈ Statement.RationalCharts.localizationAt (kummerNormalization K (Statement.mapToExtension K R) P.roots P.rootDegree) M := by
      rw [inv_eq_of_mul_eq_one_left hu']; exact hOO' (hRle (hmemE u.2))
    apply hi
    obtain ⟨Q, hQO, hQ⟩ : ∃ Q ∈ Statement.RationalCharts.localizationAt (kummerNormalization K (Statement.mapToExtension K R) P.roots P.rootDegree) M, ∏ j, P.roots j ^ a j = P.roots i * Q :=
      ⟨P.roots i ^ (a i - 1) * ∏ j ∈ Finset.univ.erase i, P.roots j ^ a j,
        Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (hOO' (hnO i)) _)
          (Subalgebra.prod_mem _ (fun j _ => Subalgebra.pow_mem _ (hOO' (hnO j)) _)),
        by rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (ha i)]⟩
    have hQ0 : Q ≠ 0 := fun h0 => hprod0 (by rw [hQ, h0, mul_zero])
    have hni0 := vgPoint_root_ne_zero P i
    have he : (P.roots i)⁻¹ = (P.fπ : E)⁻¹ * g * Q := by
      rw [hfeq, hQ]; field_simp
    rw [he]
    exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ hfinv (hOO' hgR)) hQO
  · intro hZ
    by_contra hno
    push_neg at hno
    have hpt : IsPoint R := Seeing.isPoint_of_mem_isVariety hWv (hAW hRA)
    haveI : IsLocalRing (Statement.mapToExtension K R) := isLocalRing_toE hpt
    letI : Algebra (Statement.mapToExtension K R) (kummerNormalization K (Statement.mapToExtension K R) P.roots P.rootDegree) := (Subalgebra.inclusion hRle).toRingHom.toAlgebra
    haveI : Algebra.IsIntegral (Statement.mapToExtension K R) (kummerNormalization K (Statement.mapToExtension K R) P.roots P.rootDegree) :=
      Local.Uniformization.onor_isIntegral K (Statement.mapToExtension K R) P.roots P.rootDegree hRle
    have hcm : (M.comap (algebraMap (Statement.mapToExtension K R) (kummerNormalization K (Statement.mapToExtension K R) P.roots P.rootDegree))).IsMaximal :=
      Ideal.isMaximal_under_of_isIntegral_of_isMaximal M
    have hmax := IsLocalRing.eq_maximalIdeal hcm
    let f' : Statement.mapToExtension K R := ⟨(P.fπ : E), hmemE hfR⟩
    have hf'nu : ¬ IsUnit f' := by
      intro hu
      apply hZ
      have hi := inv_mem_of_isUnit (Statement.mapToExtension K R) f' hu
      rw [← IntermediateField.coe_inv] at hi
      obtain ⟨c', hc', hce'⟩ := Subalgebra.mem_map.mp hi
      have hc'' : c' = P.fπ⁻¹ := Subtype.ext hce'
      rw [hpiR]
      refine Submodule.mem_span_singleton.mpr ⟨⟨P.fπ⁻¹, hc'' ▸ hc'⟩, ?_⟩
      rw [Subalgebra.smul_def]
      exact inv_mul_cancel₀ hfπ0
    have hf'M : f' ∈ M.comap (algebraMap (Statement.mapToExtension K R) (kummerNormalization K (Statement.mapToExtension K R) P.roots P.rootDegree)) := by
      rw [hmax]; exact (IsLocalRing.mem_maximalIdeal _).mpr hf'nu
    have hfM : (⟨(P.fπ : E), hRle (hmemE hfR)⟩ : kummerNormalization K (Statement.mapToExtension K R) P.roots P.rootDegree) ∈ M := hf'M
    apply inv_not_mem_locAt_of_mem_prime _ M hM.isPrime _ hfM hfπE0
    rw [hfeq, mul_inv, ← Finset.prod_inv_distrib]
    refine Subalgebra.mul_mem _ (hOO' hgiR) (Subalgebra.prod_mem _ (fun j _ => ?_))
    rw [← inv_pow]
    exact Subalgebra.pow_mem _ (hno j) _

end Foliation.AllRanks.Global.EtaleSpreading
