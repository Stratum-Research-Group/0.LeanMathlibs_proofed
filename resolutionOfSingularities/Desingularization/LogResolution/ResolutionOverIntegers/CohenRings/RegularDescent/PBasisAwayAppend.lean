import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.PBasisCardinality
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricPBasisChart
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace CompletedCoordinateChart
namespace PBasisLocalization

open IsLocalRing

theorem monomial_mem {R : Type*} [CommRing R] {r : ℕ} (x : Fin r → R) (α : Fin r → ℕ) (hα : ∃ i, α i ≠ 0) (I : Ideal R)
    (hx : ∀ i, x i ∈ I) : monomial x α ∈ I := by
  obtain ⟨i, hi⟩ := hα
  exact Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem (fun j => x j ^ α j) (Finset.mem_univ i))
    (Ideal.pow_mem_of_mem I (hx i) _ (Nat.pos_of_ne_zero hi))

theorem ncard_range_le {M : Type*} {r : ℕ} (f : Fin r → M) : (Set.range f).ncard ≤ r := by
  rw [← Set.image_univ]
  exact (Set.ncard_image_le Set.finite_univ).trans (by simp [Set.ncard_univ])

variable (p : ℕ) [hp : Fact p.Prime]

theorem exists_isPBasisOfRing_away_append (hK2 : PBasisOfRegularLocalRing.{u} p) (hN : PBasisSpreadsOut.{u} p) (κ : Type u) [Field κ] [CharP κ p] (hκ : (frobenius κ p).Finite)
    {S : Type u} [CommRing S] [IsNoetherianRing S] {r : ℕ} (xS : Fin r → S) (α : Fin r → ℕ) (hα : ∃ i, α i ≠ 0)
    (hreg : monomial xS α ∈ nonZeroDivisors S) (Q0 : Ideal S) [Q0.IsPrime] (hxQ : ∀ i, xS i ∈ Q0)
    (hht : Q0.height = r) (hgen : ∀ y ∈ Q0, ∃ v ∉ Q0, v * y ∈ Ideal.span (Set.range xS))
    (Rb : Type u) [CommRing Rb] [Algebra κ Rb] [Algebra.FiniteType κ Rb] (X : Fin r → Rb)
    (hX : monomial X α ∈ nonZeroDivisors Rb)
    {I : Ideal S} (hI : I = Ideal.span {monomial xS α}) {J : Ideal Rb} (hJ : J = Ideal.span {monomial X α})
    (eb : Rb ⧸ J ≃+* S ⧸ I)
    (heb : ∀ i, eb (Ideal.Quotient.mk J (X i)) = Ideal.Quotient.mk I (xS i)) :
    ∃ (c : ℕ) (W : Fin c → Rb) (g : Rb), g ∉ correspondingIdeal eb.symm Q0 ∧
      IsPBasisOfRing p (fun i => algebraMap Rb (Localization.Away g) (Fin.append X W i)) := by
  classical
  haveI : IsNoetherianRing Rb := Algebra.FiniteType.isNoetherianRing κ Rb
  have hfQ : monomial xS α ∈ Q0 := monomial_mem xS α hα Q0 hxQ
  have hIQ : I ≤ Q0 := hI ▸ (Ideal.span_singleton_le_iff_mem _).2 hfQ
  have hmemS : ∀ z : S, Ideal.Quotient.mk I z ∈ Q0.map (Ideal.Quotient.mk I) ↔ z ∈ Q0 :=
    fun z => Ideal.mem_quotient_iff_mem hIQ
  set q' := correspondingIdeal eb.symm Q0 with hq'def
  have hmem' : ∀ y : Rb, y ∈ q' ↔ eb (Ideal.Quotient.mk J y) ∈ Q0.map (Ideal.Quotient.mk I) := by
    intro y; rw [hq'def, mem_correspondingIdeal, RingEquiv.symm_symm]
  haveI hq' : q'.IsPrime := isPrime_correspondingIdeal eb.symm Q0 hIQ
  have lift : ∀ z : S, ∃ y : Rb, eb (Ideal.Quotient.mk J y) = Ideal.Quotient.mk I z := by
    intro z
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (eb.symm (Ideal.Quotient.mk I z))
    exact ⟨y, by rw [hy, RingEquiv.apply_symm_apply]⟩
  haveI : Nontrivial Rb := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have h1 : (1 : S ⧸ I) = 0 := by
      rw [← map_one eb, ← map_zero eb]; congr 1; exact Subsingleton.elim _ _
    exact (Ideal.Quotient.zero_ne_one_iff.2 (ne_top_of_le_ne_top (Ideal.IsPrime.ne_top ‹_›) hIQ)) h1.symm
  haveI : CharP Rb p := charP_of_algebra p (R := κ)
  have hFb : (frobenius Rb p).Finite :=
    LogRegularToricCharts.FlatRelativelyPerfectRecognition.frobenius_finite_of_finiteType (p := p) (algebraMap κ Rb) (RingHom.finiteType_algebraMap.2 inferInstance) hκ
  let L := Localization.AtPrime q'
  haveI : CharP L p := charP_of_algebra p (R := Rb)
  haveI : CharP (ResidueField L) p := charP_of_algebra p (R := L)
  have hXq : ∀ i, X i ∈ q' := fun i => by
    rw [hmem', heb]; exact Ideal.mem_map_of_mem _ (hxQ i)
  have hXspan : J ≤ Ideal.span (Set.range X) :=
    hJ ▸ (Ideal.span_singleton_le_iff_mem _).2 (monomial_mem X α hα _ fun i => Ideal.subset_span ⟨i, rfl⟩)
  have hmax : maximalIdeal L = Ideal.span (Set.range fun i => algebraMap Rb L (X i)) := by
    apply le_antisymm
    · rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_le_iff_le_comap]
      intro y hy
      rw [hmem'] at hy
      obtain ⟨z, hz, hzy⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hy
      obtain ⟨v, hv, hvz⟩ := hgen z hz
      obtain ⟨cc, hcc⟩ := (Submodule.mem_span_range_iff_exists_fun S).1 hvz
      obtain ⟨vt, hvt⟩ := lift v
      choose ct hct using fun i => lift (cc i)
      have hdiff : vt * y - ∑ i, ct i * X i ∈ J := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        apply eb.injective
        have h1 : eb (Ideal.Quotient.mk J (vt * y - ∑ i, ct i * X i)) =
            Ideal.Quotient.mk I (v * z - ∑ i, cc i * xS i) := by
          simp only [map_sub, map_mul, map_sum, hvt, hct, heb, hzy]
        rw [h1, map_zero, ← hcc]
        simp [smul_eq_mul]
      have hvy : vt * y ∈ Ideal.span (Set.range X) := by
        have h2 : ∑ i, ct i * X i ∈ Ideal.span (Set.range X) :=
          Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
        have h3 := Ideal.add_mem _ (hXspan hdiff) h2
        rwa [sub_add_cancel] at h3
      have hvt' : vt ∉ q' := by
        rw [hmem', hvt, hmemS]; exact hv
      have hu : IsUnit (algebraMap Rb L vt) := IsLocalization.map_units L (⟨vt, hvt'⟩ : q'.primeCompl)
      have h4 : algebraMap Rb L (vt * y) ∈ Ideal.span (Set.range fun i => algebraMap Rb L (X i)) := by
        have := Ideal.mem_map_of_mem (algebraMap Rb L) hvy
        rwa [Ideal.map_span, ← Set.range_comp] at this
      rw [map_mul] at h4
      rw [Ideal.mem_comap]
      have h5 : algebraMap Rb L y = ((hu.unit⁻¹ : Lˣ) : L) * (algebraMap Rb L vt * algebraMap Rb L y) := by
        rw [← mul_assoc, IsUnit.val_inv_mul, one_mul]
      rw [h5]; exact Ideal.mul_mem_left _ _ h4
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      rw [← Localization.AtPrime.map_eq_maximalIdeal]
      exact Ideal.mem_map_of_mem _ (hXq i)
  have hdim : ringKrullDim L = ((r : ℕ∞) : WithBot ℕ∞) := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height q' L, hq'def]
    subst hI hJ
    rw [height_correspondingIdeal hreg hX eb.symm Q0 hfQ, hht]
  haveI hregL : IsRegularLocalRing L := by
    apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
    rw [hmax, hdim]
    have h6 := Submodule.spanFinrank_span_le_ncard_of_finite (R := L)
      (Set.finite_range fun i => algebraMap Rb L (X i))
    have h7 := ncard_range_le (fun i => algebraMap Rb L (X i))
    exact_mod_cast h6.trans h7
  obtain ⟨c, b, hb⟩ := exists_isPBasis_residueField p hFb q' L
  choose W0 hW0 using fun j => residue_surjective (b j)
  choose ys hys using fun j => IsLocalization.mk'_surjective q'.primeCompl (W0 j)
  let W : Fin c → Rb := fun j => (ys j).1 * ((ys j).2 : Rb) ^ (p - 1)
  have hbR : RegularParametersPBasis.IsPBasisOverPthPowers p (fun j => residue L (W0 j)) := by
    have : (fun j => residue L (W0 j)) = b := funext hW0
    rw [this]
    exact isPBasisOverPthPowers_of_isPBasisOfRing (p := p) ((isPBasis_iff_isPBasisOfRing b).1 hb)
  have hdat : RegularParametersPBasis.RegularParametersAndResiduePBasis p κ L r c (fun i => algebraMap Rb L (X i)) W0 :=
    { ffin := hκ, eft := inferInstance, reg := hregL, dim := hdim, rsop := hmax, pbasis := hbR }
  have h1 := hK2 κ L r c _ W0 hdat
  let w : Fin (r + c) → Lˣ := Fin.append (fun _ => 1) (fun j => (IsLocalization.map_units L (ys j).2).unit)
  have h2 := isPBasisOfRing_mul_unit_pow p h1 w
  have h3 : (fun i => Fin.append (fun i => algebraMap Rb L (X i)) W0 i * ((w i : Lˣ) : L) ^ p) =
      fun i => algebraMap Rb L (Fin.append X W i) := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp [w]
    · simp only [w, Fin.append_right, IsUnit.unit_spec, W, map_mul, map_pow]
      rw [← hys j]
      have hs1 : IsLocalization.mk' L (ys j).1 (ys j).2 * algebraMap Rb L ((ys j).2 : Rb) = algebraMap Rb L (ys j).1 :=
        IsLocalization.mk'_spec L _ _
      calc IsLocalization.mk' L (ys j).1 (ys j).2 * algebraMap Rb L ((ys j).2 : Rb) ^ p
          = IsLocalization.mk' L (ys j).1 (ys j).2 * algebraMap Rb L ((ys j).2 : Rb) *
              algebraMap Rb L ((ys j).2 : Rb) ^ (p - 1) := by
            rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel hp.out.one_lt.le]
        _ = _ := by rw [hs1]
  rw [h3] at h2
  obtain ⟨g, hg, hpb⟩ := hN Rb q' (r + c) (Fin.append X W) hFb h2
  exact ⟨c, W, g, hg, hpb⟩

end PBasisLocalization
end CompletedCoordinateChart
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
