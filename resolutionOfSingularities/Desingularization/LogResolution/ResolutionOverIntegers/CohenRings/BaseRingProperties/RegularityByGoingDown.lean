import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.BaseRingProperties.RadicalCompletion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularFormalFibers.JacobianFormalFiber
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence.CompletionSeparability
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison IsLocalRing
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (IsPartOfRegularSystemOfParameters)
universe u

theorem isRegularLocalRing_of_residueField_finite {R O' A₀ A' : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [CommRing O'] [IsRegularLocalRing O']
    [CommRing A₀] [IsDomain A₀] [IsLocalRing A₀] [IsIntegrallyClosed A₀] [CommRing A'] [IsDomain A'] [IsLocalRing A']
    [Algebra R A₀] [Algebra O' A'] [Algebra A₀ A'] [IsLocalHom (algebraMap R A₀)] [IsLocalHom (algebraMap O' A')]
    [IsLocalHom (algebraMap A₀ A')] (ρ : R →+* O') [IsLocalHom ρ] (c : IsCompletionOf R A₀) (c' : IsCompletionOf O' A')
    (hsq : ∀ a, algebraMap A₀ A' (algebraMap R A₀ a) = algebraMap O' A' (ρ a))
    (hfin : ∃ k : ℕ, maximalIdeal O' ^ k ≤ (maximalIdeal R).map ρ) (hres : (ResidueField.map ρ).Finite) (π : R)
    (hπm : π ∈ maximalIdeal R) (h00 : algebraMap R A₀ π ≠ 0) (h0' : algebraMap A₀ A' (algebraMap R A₀ π) ≠ 0)
    (hdim : ringKrullDim (A₀ ⧸ Ideal.span {algebraMap R A₀ π}) = ringKrullDim (A' ⧸ Ideal.span {algebraMap O' A' (ρ π)}))
    (C : Type u) [Field C] [IsAlgClosed C] [Algebra (FractionRing A₀) C] (VC : ValuationSubring C)
    (v1 : ∀ y : A₀, algebraMap (FractionRing A₀) C (algebraMap A₀ (FractionRing A₀) y) ∈ VC)
    (v2 : ∀ y ∈ maximalIdeal A₀, VC.valuation (algebraMap (FractionRing A₀) C (algebraMap A₀ (FractionRing A₀) y)) < 1)
    (hsep : FractionFieldSeparableOfFinite A₀ A') (hun : CentredEmbeddingsUnique A₀ A' C VC) {s : ℕ} (x : Fin s → O') (α : Fin s → ℕ) (hx : IsPartOfRegularSystemOfParameters x)
    (hα : ∀ l, 1 ≤ α l) (hs : Ideal.span {ρ π} = Ideal.span {∏ l, x l ^ α l})
    (hrad : ∀ P : Ideal R, P.IsPrime → (P.map (algebraMap R A₀)).IsRadical)
    (hI : ∀ P Q : Ideal O', P.IsPrime → Q.IsPrime → ρ π ∈ P → P.comap ρ = Q.comap ρ → P = Q) :
    IsRegularLocalRing R ∧ (maximalIdeal R).map ρ = maximalIdeal O' ∧ (∀ y, ∃ r, y - ρ r ∈ maximalIdeal O') ∧
      ∃ x0 : Fin s → R, IsPartOfRegularSystemOfParameters x0 ∧ (∀ l, ∃ w : O', IsUnit w ∧ ρ (x0 l) = x l * w) ∧
        Ideal.span {π} = Ideal.span {∏ l, x0 l ^ α l} := by
  letI : Algebra R O' := ρ.toAlgebra
  letI : Algebra R A' := ((algebraMap O' _).comp ρ).toAlgebra
  have t1 : IsScalarTower R O' A' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have t2 : IsScalarTower R A₀ A' := IsScalarTower.of_algebraMap_eq fun a => (hsq a).symm
  have l4 : IsLocalHom (algebraMap R O') := ‹IsLocalHom ρ›
  have := c'.ff
  have := c.ff
  have := c.noeth
  have := c'.noeth
  have hbij : Function.Bijective (algebraMap (A₀) (A')) :=
    bijective_algebraMap_of_isAdicComplete c.complete c'.complete (exists_maximalIdeal_pow_le_map_completion c.maxl c'.maxl hfin) (finite_residueFieldMap_completion c.res c'.res hres) _ h00
      (map_nonunit (algebraMap R _) _ hπm) h0' (by rw [hsq]; exact hdim) C VC v1 v2 hsep hun
  have : Module.Flat (A₀) (A') := RingHom.flat_algebraMap_iff.1 (RingHom.Flat.of_bijective hbij)
  have : Module.Flat R (A') := Module.Flat.trans R (A₀) _
  have : Module.Flat R O' := flat_of_flat_of_faithfullyFlat (O := R) (O' := O') (A' := A')
  have hm := map_maximalIdeal_eq_of_bijective_completion c.maxl c'.maxl hbij
  have hr := bijective_residueFieldMap_of_bijective_completion c.res c'.res hbij
  obtain ⟨r1, r2⟩ := regularMonomialDescendsAlongFlatLocal.{u} R O' s x α π hm hr hx hα hs
    (fun P hP => by
      have := hP.1.1
      exact isRadical_map_of_faithfullyFlat (A₀ := A₀) (A' := A') (RingHom.ext hsq) hbij P (hrad P this))
    (eq_of_comap_span_eq ρ π x hx (fun l => by
      refine (Ideal.span_singleton_le_iff_mem _).1 (hs.le.trans (Ideal.span_singleton_le_span_singleton.2 ?_))
      exact (dvd_pow_self _ (by have := hα l; omega)).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ l)))
      hI)
  refine ⟨r1, hm, fun y => ?_, r2⟩
  obtain ⟨q, hq⟩ := hr.2 (residue O' y)
  obtain ⟨r, rfl⟩ := residue_surjective q
  exact ⟨r, by rw [← residue_eq_zero_iff, map_sub, ← hq, ResidueField.map_residue]; exact sub_self _⟩

theorem isRegularLocalRing_of_goingDownOver {k R₁ B R O' : Type u} [CommRing k] (hnc : NormalCompletion k) (hrc : ReducedCompletion k) [CommRing R₁] [IsDomain R₁]
    [IsIntegrallyClosed R₁] [IsNoetherianRing R₁] [Algebra k R₁] [Algebra.FiniteType k R₁] [CommRing B] (f : R₁ →+* B)
    (z : Ideal B) [z.IsPrime] [CommRing R] [IsLocalRing R] [Algebra R₁ R] [IsLocalization.AtPrime R (z.comap f)]
    [CommRing O'] [IsRegularLocalRing O'] [Algebra B O'] [IsLocalization.AtPrime O' z] (ρ : R →+* O') [IsLocalHom ρ]
    (hρ : ∀ r, ρ (algebraMap R₁ R r) = algebraMap B O' (f r)) (π : R₁) (hπ : f π ∈ z)
    (hft : ((Ideal.Quotient.mk (Ideal.span {f π})).comp f).FiniteType) (hinj : LocalizedBlowupRing.InjectiveOnPrimesOver f π) (hd : LocalizedBlowupRing.GoingDownOver f π z)
    {s : ℕ} (x : Fin s → O') (α : Fin s → ℕ) (hx : IsPartOfRegularSystemOfParameters x) (hα : ∀ l, 1 ≤ α l)
    (hs : Ideal.span {ρ (algebraMap R₁ R π)} = Ideal.span {∏ l, x l ^ α l})
    (hE : ∀ (A₀ : Type u) [CommRing A₀] [IsDomain A₀] [IsLocalRing A₀] [Algebra R A₀] [IsLocalHom (algebraMap R A₀)]
      [IsDomain (CohenStructureAndGRings.LocalCompletion O')] [Algebra A₀ (CohenStructureAndGRings.LocalCompletion O')], IsCompletionOf R A₀ →
      (∀ a, algebraMap A₀ (CohenStructureAndGRings.LocalCompletion O') (algebraMap R A₀ a) = algebraMap O' _ (ρ a)) →
      algebraMap R A₀ (algebraMap R₁ R π) ≠ 0 →
      ∃ (C : Type u) (_ : Field C) (_ : IsAlgClosed C) (_ : Algebra (FractionRing A₀) C) (VC : ValuationSubring C),
        (∀ y : A₀, algebraMap (FractionRing A₀) C (algebraMap A₀ (FractionRing A₀) y) ∈ VC) ∧
        (∀ y ∈ maximalIdeal A₀, VC.valuation (algebraMap (FractionRing A₀) C (algebraMap A₀ (FractionRing A₀) y)) < 1) ∧
        FractionFieldSeparableOfFinite A₀ (CohenStructureAndGRings.LocalCompletion O') ∧ CentredEmbeddingsUnique A₀ (CohenStructureAndGRings.LocalCompletion O') C VC) :
    IsRegularLocalRing R ∧ (maximalIdeal R).map ρ = maximalIdeal O' ∧ (∀ y, ∃ r, y - ρ r ∈ maximalIdeal O') ∧
      ∃ x0 : Fin s → R, IsPartOfRegularSystemOfParameters x0 ∧ (∀ l, ∃ w : O', IsUnit w ∧ ρ (x0 l) = x l * w) ∧
        Ideal.span {algebraMap R₁ R π} = Ideal.span {∏ l, x0 l ^ α l} := by
  let L := Localization.AtPrime (z.comap f)
  have hL : IsNoetherianRing L := IsLocalization.isNoetherianRing (z.comap f).primeCompl L inferInstance
  have : IsNoetherianRing R := IsLocalization.isNoetherianRing (z.comap f).primeCompl R inferInstance
  have : IsDomain L := IsLocalization.isDomain_localization (z.comap f).primeCompl_le_nonZeroDivisors
  obtain ⟨hdom, hic⟩ := hnc R₁ (z.comap f) inferInstance
    (isIntegrallyClosed_of_isLocalization L (z.comap f).primeCompl (z.comap f).primeCompl_le_nonZeroDivisors)
  let e : R ≃+* L := (IsLocalization.algEquiv (z.comap f).primeCompl R L).toRingEquiv
  have cL := isCompletionOf_localCompletion L
  have c' := isCompletionOf_localCompletion O'
  have he : IsLocalHom (e : R →+* L) := IsLocalHom.of_surjective _ e.surjective
  have he' : IsLocalHom (e.symm : L →+* R) := IsLocalHom.of_surjective _ e.symm.surjective
  letI aR : Algebra R (CohenStructureAndGRings.LocalCompletion L) := ((algebraMap L (CohenStructureAndGRings.LocalCompletion L)).comp (e : R →+* L)).toAlgebra
  have lR : IsLocalHom (algebraMap R (CohenStructureAndGRings.LocalCompletion L)) := RingHom.isLocalHom_comp _ _
  have hfl : Module.Flat R (CohenStructureAndGRings.LocalCompletion L) := by
    have := cL.ff
    exact RingHom.Flat.comp (RingHom.Flat.of_bijective (f := (e : R →+* L)) e.bijective)
      (RingHom.flat_algebraMap_iff.2 inferInstance)
  have c : IsCompletionOf R (CohenStructureAndGRings.LocalCompletion L) :=
    { noeth := cL.noeth, complete := cL.complete, ff := Module.FaithfullyFlat.of_flat_of_isLocalHom
      maxl := by
        change (maximalIdeal R).map ((algebraMap L (CohenStructureAndGRings.LocalCompletion L)).comp (e : R →+* L)) = _
        rw [← Ideal.map_map, IsLocalRing.map_maximalIdeal_of_surjective (e : R →+* L) e.surjective, cL.maxl]
      res := by
        have : ResidueField.map (algebraMap R (CohenStructureAndGRings.LocalCompletion L)) =
            (ResidueField.map (algebraMap L (CohenStructureAndGRings.LocalCompletion L))).comp (ResidueField.map (e : R →+* L)) :=
          ResidueField.map_comp _ _
        rw [this]; exact cL.res.comp (ResidueField.mapEquiv e).bijective }
  have lρ : IsLocalHom (ρ.comp (e.symm : L →+* R)) := RingHom.isLocalHom_comp _ _
  letI : Algebra (CohenStructureAndGRings.LocalCompletion L) (CohenStructureAndGRings.LocalCompletion O') := (localCompletionMap (ρ.comp (e.symm : L →+* R))).toAlgebra
  have l3 : IsLocalHom (algebraMap (CohenStructureAndGRings.LocalCompletion L) (CohenStructureAndGRings.LocalCompletion O')) := isLocalHom_localCompletionMap _
  have hsq : ∀ a, algebraMap (CohenStructureAndGRings.LocalCompletion L) (CohenStructureAndGRings.LocalCompletion O') (algebraMap R (CohenStructureAndGRings.LocalCompletion L) a) = algebraMap O' _ (ρ a) := fun a =>
    (localCompletionMap_algebraMap (ρ.comp (e.symm : L →+* R)) (e a)).trans (by simp)
  have hreg := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers.DerivationExtension.isRegularLocalRing_localCompletion O'
  have hd' : IsDomain (CohenStructureAndGRings.LocalCompletion O') := (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.FactorialityOfRegularLocalRings.isDomain_and_uniqueFactorizationMonoid_of_isRegularLocalRing _).1
  have hdO : IsDomain O' := (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.FactorialityOfRegularLocalRings.isDomain_and_uniqueFactorizationMonoid_of_isRegularLocalRing _).1
  have := c'.ff
  have := c.noeth
  have := c'.noeth
  have hπm := (IsLocalization.AtPrime.to_map_mem_maximal_iff R (z.comap f) π).2 hπ
  have h0 : ρ (algebraMap R₁ R π) ≠ 0 := fun h => by
    rw [h, eq_comm, Ideal.span_singleton_eq_bot.2 rfl, Ideal.span_singleton_eq_bot] at hs
    exact Finset.prod_ne_zero_iff.2 (fun l _ => pow_ne_zero _ (FaithfullyFlatRegularParameters.prime_of_isPartOfRegularSystemOfParameters x hx l).ne_zero) hs
  have h0' : algebraMap (CohenStructureAndGRings.LocalCompletion L) (CohenStructureAndGRings.LocalCompletion O') (algebraMap R _ (algebraMap R₁ R π)) ≠ 0 := by
    rw [hsq]; exact fun h => h0 (FaithfulSMul.algebraMap_injective O' (CohenStructureAndGRings.LocalCompletion O') (h.trans (map_zero _).symm))
  have h00 : algebraMap R (CohenStructureAndGRings.LocalCompletion L) (algebraMap R₁ R π) ≠ 0 := fun h => h0' (by rw [h, map_zero])
  obtain ⟨C, _, _, _, VC, v1, v2, hsep, hun⟩ := hE (CohenStructureAndGRings.LocalCompletion L) c hsq h00
  have hfin := LocalizedBlowupRing.exists_maximalIdeal_pow_le_map_of_injectiveOnPrimesOver f z ρ hρ π hπ hinj
  have hres := LocalizedBlowupRing.residueFieldMap_finite_of_injectiveOnPrimesOver f z ρ hρ π hπ hft hinj
  have hdim := LocalizedBlowupRing.ringKrullDim_completion_quotient_span_eq f z ρ hρ π hπ hinj hd c c'
  exact isRegularLocalRing_of_residueField_finite ρ c c' hsq hfin hres _ hπm h00 h0' hdim C VC v1 v2 hsep hun x α hx hα hs
    (fun P hP => by
      have : (P.map (e : R →+* L)).IsPrime := Ideal.map_isPrime_of_equiv e
      have h := isRadical_map_localCompletion hrc (z.comap f) (P.map (e : R →+* L))
      rwa [Ideal.map_map] at h) (LocalizedBlowupRing.eq_of_comap_eq_of_injectiveOnPrimesOver f z ρ hρ π hinj)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence.CompletionSeparability
