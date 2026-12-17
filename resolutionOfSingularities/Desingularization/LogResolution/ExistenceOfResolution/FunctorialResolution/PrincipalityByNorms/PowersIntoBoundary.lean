import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncOfPrincipalBoundary.UnitGeneralization
import Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.UntiltNormJacobian.PartialRegularSystem
import Desingularization.LogResolution.ResolutionOverIntegers.SncLocalRings.SncAtLocalRings.RegularSystemOfParametersDescent
import Desingularization.LogResolution.ResolutionOverIntegers.SncLocalRings.SncAtLocalRings.RegularSystemOfParametersDescentSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.MonomialDivisibility
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.StrictNormalCrossingsDescent
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.PowersIntoBoundary
open AlgebraicGeometry CategoryTheory Topology

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.exists_dvd_pow_of_forall_prime {A : Type*} [CommRing A] {g h : A}
    (hP : ∀ P : Ideal A, P.IsPrime → g ∈ P → h ∈ P) : ∃ M : ℕ, g ∣ h ^ M := by
  have hr : h ∈ (Ideal.span {g}).radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro P ⟨hle, hPp⟩
    exact hP P hPp (hle (Ideal.mem_span_singleton_self g))
  obtain ⟨M, hM⟩ := hr
  exact ⟨M, Ideal.mem_span_singleton.1 hM⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.powerFactorsIntoBoundary : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.PowerFactorsIntoBoundary.{u} := by
  classical
  intro Y B I y hgood hcl r b ι hι hcol
  obtain ⟨hreg, m, z, hspan, hdim, ⟨σ, hσ, hcolz⟩, ⟨U, f, hyU, hfnzd, hIf⟩, hsupp⟩ := hgood
  have := hreg
  have : IsDomain (Y.presheaf.stalk y) := _root_.Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isDomain _
  have hz : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters z := _root_.Desingularization.LogResolution.ExistenceOfResolution.LocalDescent.RegularLocalRings.RegularSystemsOfParameters.Descent.isPartOfRegularSystemOfParameters_of_span_eq_maximalIdeal z hspan hdim
  have : Finite {n : ℕ // y ∈ B n} := Finite.of_injective σ hσ
  let _ : Fintype {n : ℕ // y ∈ B n} := Fintype.ofFinite _
  let e' : {n : ℕ // y ∈ B n} ≃ Fin (Fintype.card {n : ℕ // y ∈ B n}) := Fintype.equivFin _
  let x : Fin (Fintype.card {n : ℕ // y ∈ B n}) → Y.presheaf.stalk y := fun t => z (σ (e'.symm t))
  have hx : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters x :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.LocalDescent.RegularLocalRings.RegularSystemsOfParameters.Descent.isPartOfRegularSystemOfParameters_comp_injective z hz (fun t => σ (e'.symm t)) (hσ.comp e'.symm.injective)
  have hfd : ∃ M : ℕ, Y.presheaf.germ U.1 y hyU f ∣ (∏ t, x t) ^ M := by
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.exists_dvd_pow_of_forall_prime (fun P hP hfP => ?_)
    obtain ⟨y', h, hu⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncOfPrincipalBoundary.exists_generization_isUnit_iff Y y P (hP := hP)
    have hy'U : y' ∈ U.1 := h.mem_open U.1.isOpen hyU
    have hnu : ¬ IsUnit (Y.presheaf.germ U.1 y' hy'U f) := by
      have e1 : Y.presheaf.stalkSpecializes h (Y.presheaf.germ U.1 y hyU f) = Y.presheaf.germ U.1 y' hy'U f := by
        rw [← CategoryTheory.comp_apply, TopCat.Presheaf.germ_stalkSpecializes]
      rw [← e1, hu, not_not]; exact hfP
    have hsup : y' ∈ (I.support : Set Y) := by
      rw [SetLike.mem_coe, Scheme.IdealSheafData.mem_support_iff_of_mem hy'U, Scheme.mem_zeroLocus_iff]
      intro g hg hmem
      rw [hIf] at hg
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hg
      rw [Scheme.basicOpen_mul] at hmem
      exact hnu ((Scheme.mem_basicOpen _ _ _ hy'U).1 hmem.2)
    obtain ⟨n, hn⟩ := hsupp y' h hsup
    have hyn : y ∈ B n := h.mem_closed (hcl n) hn
    have hzP : z (σ ⟨n, hyn⟩) ∈ P := by
      by_contra hzP
      exact ((hcolz ⟨n, hyn⟩ y' h).1 hn) ((hu _).2 hzP)
    refine P.mem_of_dvd (Finset.dvd_prod_of_mem x (Finset.mem_univ (e' ⟨n, hyn⟩))) ?_
    simpa [x] using hzP
  obtain ⟨M, hM⟩ := hfd
  rw [← Finset.prod_pow] at hM
  obtain ⟨μ, w, hw, hfw, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.dvdMonomialIsUnitMulMonomial _ _ x (fun _ => M) _ hx hM
  have hbk : ∀ t, ∃ (k : ℕ) (wt : Y.presheaf.stalk y), 0 < k ∧ IsUnit wt ∧
      b (ι (e'.symm t)) = wt * x t ^ k := by
    intro t
    have hd : ∃ M : ℕ, b (ι (e'.symm t)) ∣ x t ^ M := by
      refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.exists_dvd_pow_of_forall_prime (fun P hP hbP => ?_)
      obtain ⟨y', h, hu⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncOfPrincipalBoundary.exists_generization_isUnit_iff Y y P (hP := hP)
      have hnu : ¬ IsUnit (Y.presheaf.stalkSpecializes h (b (ι (e'.symm t)))) := by
        rw [hu, not_not]; exact hbP
      have h1 := (hcolz (e'.symm t) y' h).1 ((hcol (e'.symm t) y' h).2 hnu)
      by_contra hxP
      exact h1 ((hu _).2 hxP)
    obtain ⟨M', hM'⟩ := hd
    have hM'' : b (ι (e'.symm t)) ∣ ∏ t', x t' ^ (if t' = t then M' else 0) := by
      rw [Finset.prod_eq_single t (fun t' _ ht' => by rw [if_neg ht', pow_zero]) (by simp), if_pos rfl]
      exact hM'
    obtain ⟨ν, wt, hwt, hbν, hνle⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.dvdMonomialIsUnitMulMonomial _ _ x _ _ hx hM''
    have hprod : ∏ t', x t' ^ ν t' = x t ^ ν t := by
      refine Finset.prod_eq_single t (fun t' _ ht' => ?_) (by simp)
      have := hνle t'
      rw [if_neg ht'] at this
      rw [Nat.le_zero.1 this, pow_zero]
    refine ⟨ν t, wt, Nat.pos_of_ne_zero (fun h0 => ?_), hwt, by rw [hbν, hprod]⟩
    have hbu : IsUnit (b (ι (e'.symm t))) := by rw [hbν, hprod, h0, pow_zero, mul_one]; exact hwt
    have h2 := (hcol (e'.symm t) y (specializes_refl y)).1 (e'.symm t).2
    rw [TopCat.Presheaf.stalkSpecializes_refl] at h2
    exact h2 hbu
  choose k wt hk hwt hbk using hbk
  set N := ∏ t, k t with hNdef
  have hN : 0 < N := Finset.prod_pos (fun t _ => hk t)
  have hkN : ∀ t, k t * (N / k t) = N := fun t =>
    Nat.mul_div_cancel' (Finset.dvd_prod_of_mem k (Finset.mem_univ t))
  let q : Fin (Fintype.card {n : ℕ // y ∈ B n}) → ℕ := fun t => μ t * (N / k t)
  let e : Fin r → ℕ := fun i => ∑ t ∈ Finset.univ.filter (fun t => ι (e'.symm t) = i), q t
  let u : (Y.presheaf.stalk y)ˣ := ∏ t, ((hwt t).unit⁻¹) ^ q t
  refine ⟨N, e, U, hyU, f, hN, hIf, w ^ N * (u : Y.presheaf.stalk y), (hw.pow N).mul u.isUnit, ?_⟩
  have hxk : ∀ t, x t ^ k t = (((hwt t).unit⁻¹ : (Y.presheaf.stalk y)ˣ) : Y.presheaf.stalk y) * b (ι (e'.symm t)) := by
    intro t
    rw [hbk t, ← mul_assoc, (hwt t).val_inv_mul, one_mul]
  have hxt : ∀ t, x t ^ (μ t * N) =
      (((hwt t).unit⁻¹ : (Y.presheaf.stalk y)ˣ) : Y.presheaf.stalk y) ^ q t * b (ι (e'.symm t)) ^ q t := by
    intro t
    rw [← hkN t, show μ t * (k t * (N / k t)) = k t * q t by simp only [q]; ring, pow_mul, hxk t, mul_pow]
  have hb : ∏ i, b i ^ e i = ∏ t, b (ι (e'.symm t)) ^ q t := by
    simp only [e, ← Finset.prod_pow_eq_pow_sum]
    rw [← Finset.prod_fiberwise Finset.univ (fun t => ι (e'.symm t)) (fun t => b (ι (e'.symm t)) ^ q t)]
    refine Finset.prod_congr rfl (fun i _ => Finset.prod_congr rfl (fun t ht => ?_))
    rw [(Finset.mem_filter.1 ht).2]
  rw [hfw, mul_pow, ← Finset.prod_pow]
  simp only [← pow_mul]
  rw [Finset.prod_congr rfl (fun t _ => hxt t), Finset.prod_mul_distrib, hb, mul_assoc]
  congr 2
  simp only [u, Units.coe_prod, Units.val_pow_eq_pow_val]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.PowersIntoBoundary
