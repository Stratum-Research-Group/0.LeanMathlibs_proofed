import Desingularization.LogResolution.ExistenceOfResolution.CenteredEmbeddings.CenteredAtMaximalIdeal
import Desingularization.LogResolution.ExistenceOfResolution.CenteredEmbeddings.ConductorDerivative
import Desingularization.LogResolution.ExistenceOfResolution.CenteredEmbeddings.PrimitiveElementCenters
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularityAndEtaleConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsStandardEtaleGenerator.StandardEtaleGenerator
section
section

open Polynomial IntermediateField

variable {O B K L C : Type*} [CommRing O] [IsDomain O] [IsLocalRing O] [IsIntegrallyClosed O]
  [CommRing B] [IsDomain B] [Field K] [Field L] [Field C] [IsAlgClosed C]
  [Algebra O B] [Algebra.IsIntegral O B] [Algebra O K] [IsFractionRing O K] [Algebra B L]
  [IsFractionRing B L] [Algebra K L] [Algebra O L] [IsScalarTower O K L] [IsScalarTower O B L]
  [Algebra K C]

omit [IsLocalRing O] [IsIntegrallyClosed O] [IsDomain O] [IsDomain B] [Algebra.IsIntegral O B]
  [IsFractionRing O K] [IsFractionRing B L] [IsAlgClosed C] [Algebra O L] [IsScalarTower O K L]
  [IsScalarTower O B L] in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsStandardEtaleGenerator.exists_algHom_eq_root [FiniteDimensional K L] (a : B) (hprim : K⟮algebraMap B L a⟯ = ⊤)
    (r : C) (hr : r ∈ ((minpoly K (algebraMap B L a)).map (algebraMap K C)).roots) :
    ∃ ε : L →ₐ[K] C, ε (algebraMap B L a) = r := by
  have hint : IsIntegral K (algebraMap B L a) := Algebra.IsIntegral.isIntegral _
  have hra : r ∈ (minpoly K (algebraMap B L a)).aroots C := hr
  let φ := (algHomAdjoinIntegralEquiv K hint).symm ⟨r, hra⟩
  exact ⟨φ.comp ((IntermediateField.equivOfEq hprim.symm).toAlgHom.comp
      (IntermediateField.topEquiv (F := K) (E := L)).symm.toAlgHom),
    algHomAdjoinIntegralEquiv_symm_apply_gen K hint ⟨r, hra⟩⟩

omit [IsDomain B] in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsStandardEtaleGenerator.minpoly_map_residue_eq (V : ValuationSubring C)
    (hV : ∀ x : O, algebraMap K C (algebraMap O K x) ∈ V)
    (hloc : ∀ x : O, V.valuation (algebraMap K C (algebraMap O K x)) < 1 ↔
      x ∈ IsLocalRing.maximalIdeal O)
    (q : Ideal B) (a : B) (ha : a ∈ q)
    (hother : ∀ Q : Ideal B, Q.IsPrime → Q.comap (algebraMap O B) = IsLocalRing.maximalIdeal O →
      Q ≠ q → a - 1 ∈ Q)
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (ε₀ : L →ₐ[K] C) (h₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.CenteredEmbeddings.IsCenteredAt V q ε₀)
    (huniq : ∀ ε₁ ε₂ : L →ₐ[K] C, _root_.Desingularization.LogResolution.ExistenceOfResolution.CenteredEmbeddings.IsCenteredAt V q ε₁ → _root_.Desingularization.LogResolution.ExistenceOfResolution.CenteredEmbeddings.IsCenteredAt V q ε₂ → ε₁ = ε₂)
    (hprim : K⟮algebraMap B L a⟯ = ⊤) :
    (minpoly O a).map (IsLocalRing.residue O) =
      X * (X - 1) ^ ((minpoly O a).natDegree - 1) := by
  classical
  set f := minpoly O a with hf
  have hint : IsIntegral O (algebraMap B L a) :=
    (Algebra.IsIntegral.isIntegral (R := O) a).map (IsScalarTower.toAlgHom O B L)
  have hintK : IsIntegral K (algebraMap B L a) := hint.tower_top
  have hp : minpoly K (algebraMap B L a) = f.map (algebraMap O K) := by
    rw [hf, minpoly.isIntegrallyClosed_eq_field_fractions' K hint,
      minpoly.algebraMap_eq (IsFractionRing.injective B L)]
  set P := (minpoly K (algebraMap B L a)).map (algebraMap K C) with hP
  have hPm : P.Monic := (minpoly.monic hintK).map _
  have hP0 : P ≠ 0 := hPm.ne_zero
  have hsplit : P.Splits := IsAlgClosed.splits P
  have hsep : P.Separable :=
    Polynomial.Separable.map (Algebra.IsSeparable.isSeparable K (algebraMap B L a))
  have hnd : P.roots.Nodup := nodup_roots hsep
  set r₀ := ε₀ (algebraMap B L a) with hr₀
  have hr₀root : r₀ ∈ P.roots := by
    rw [mem_roots hP0, IsRoot, hP, eval_map, ← aeval_def, hr₀, aeval_algHom_apply, minpoly.aeval,
      map_zero]
  have hv0 : V.valuation r₀ < 1 := (h₀ a).mpr ha
  have hinV : ∀ r ∈ P.roots, r ∈ V := fun r hr => by
    obtain ⟨ε, hε⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsStandardEtaleGenerator.exists_algHom_eq_root a hprim r hr
    rw [← hε]
    exact (V.valuation_le_one_iff _).mp (_root_.Desingularization.LogResolution.ExistenceOfResolution.CenteredEmbeddings.valuation_embedding_le_one V hV ε a)
  have hone : ∀ r ∈ P.roots.erase r₀, V.valuation (r - 1) < 1 := by
    intro r hr
    rw [hnd.mem_erase_iff] at hr
    obtain ⟨hne, hrP⟩ := hr
    obtain ⟨ε, hεa⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsStandardEtaleGenerator.exists_algHom_eq_root a hprim r hrP
    obtain ⟨Q, hQ, hmemQ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.CenteredEmbeddings.exists_isPrime_center (S := B) V hV ε
    have hQq : Q ≠ q := by
      intro hQq
      have hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.CenteredEmbeddings.IsCenteredAt V q ε := fun s => by rw [← hmemQ, hQq]
      exact hne (by rw [← hεa, huniq ε ε₀ hc h₀])
    have h1 := (hmemQ (a - 1)).mp (hother Q hQ (_root_.Desingularization.LogResolution.ExistenceOfResolution.CenteredEmbeddings.comap_center_eq_maximalIdeal V hloc ε Q hmemQ) hQq)
    rwa [map_sub, map_one, map_sub, map_one, hεa] at h1
  let ψ : O →+* V := ((algebraMap K C).comp (algebraMap O K)).codRestrict V hV
  let φ : C → V := fun r => if h : r ∈ V then ⟨r, h⟩ else 0
  have hφ : ∀ r ∈ P.roots, ((φ r : V) : C) = r := fun r hr => by simp [φ, hinV r hr]
  have hfψ : f.map ψ = (((P.roots.map φ).map (fun s => X - Polynomial.C s)).prod) := by
    apply Polynomial.map_injective (algebraMap V C) Subtype.val_injective
    rw [Polynomial.map_map, Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
    have e1 : (algebraMap V C).comp ψ = (algebraMap K C).comp (algebraMap O K) := by
      ext x; rfl
    rw [e1, ← Polynomial.map_map, ← hp]
    rw [← hP]
    conv_lhs => rw [hsplit.eq_prod_roots_of_monic hPm]
    congr 1
    apply Multiset.map_congr rfl
    intro r hr
    simp [Polynomial.map_sub, hφ r hr]
  have hcard : (P.roots.erase r₀).card = f.natDegree - 1 := by
    rw [Multiset.card_erase_of_mem hr₀root, ← hsplit.natDegree_eq_card_roots, hP, hp,
      natDegree_map, natDegree_map_eq_of_injective (IsFractionRing.injective O K),
      Nat.pred_eq_sub_one]
  have h0 : IsLocalRing.residue V (φ r₀) = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff, hφ r₀ hr₀root]
    exact hv0
  have h1 : ∀ r ∈ P.roots.erase r₀, IsLocalRing.residue V (φ r) = 1 := by
    intro r hr
    have : IsLocalRing.residue V (φ r - 1) = 0 := by
      rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
      push_cast
      rw [hφ r (Multiset.mem_of_mem_erase hr)]
      exact hone r hr
    rwa [map_sub, map_one, sub_eq_zero] at this
  have hm : (((P.roots.erase r₀).map φ).map (fun s => X - Polynomial.C s)).map
      (Polynomial.map (IsLocalRing.residue V)) =
      Multiset.replicate (f.natDegree - 1) (X - 1) := by
    rw [Multiset.eq_replicate]
    refine ⟨by simp [hcard], ?_⟩
    intro g hg
    simp only [Multiset.mem_map] at hg
    obtain ⟨_, ⟨_, ⟨r, hr, rfl⟩, rfl⟩, rfl⟩ := hg
    simp [Polynomial.map_sub, h1 r hr]
  have hres : (f.map ψ).map (IsLocalRing.residue V) = X * (X - 1) ^ (f.natDegree - 1) := by
    rw [hfψ, ← Multiset.cons_erase hr₀root, Multiset.map_cons, Multiset.map_cons,
      Multiset.prod_cons, Polynomial.map_mul, Polynomial.map_multiset_prod, hm,
      Multiset.prod_replicate]
    simp [Polynomial.map_sub, h0]
  have hψmax : ∀ x : O, IsLocalRing.residue V (ψ x) = 0 ↔ x ∈ IsLocalRing.maximalIdeal O :=
    fun x => by
      rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff, ← hloc]
      rfl
  set h : O[X] := X * (X - 1) ^ (f.natDegree - 1) with hh
  have hhV : (h.map ψ).map (IsLocalRing.residue V) = X * (X - 1) ^ (f.natDegree - 1) := by
    simp [h, Polynomial.map_sub]
  have hhO : h.map (IsLocalRing.residue O) = X * (X - 1) ^ (f.natDegree - 1) := by
    simp [h, Polynomial.map_sub]
  rw [← hhO]
  ext i
  rw [coeff_map, coeff_map, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, ← hψmax,
    map_sub, map_sub]
  have := congrArg (fun g => g.coeff i) (hres.trans hhV.symm)
  simp only [coeff_map] at this
  exact sub_eq_zero.mpr this

end

universe u

open Polynomial IntermediateField in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.existsStandardEtaleGenerator : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsStandardEtaleGenerator.{u} := by
  intro O B K L C _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ VC qq hqq hV hm hone
  have : FiniteDimensional K L := .of_isLocalization O B (nonZeroDivisors O)
  have hloc := _root_.Desingularization.LogResolution.ExistenceOfResolution.CenteredEmbeddings.valuation_lt_one_iff_mem_maximalIdeal (O := O) (K := K) VC hV hm
  have hqc : qq.comap (algebraMap O B) = IsLocalRing.maximalIdeal O :=
    IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_under_of_isIntegral_of_isMaximal qq)
  obtain ⟨a, ha, hother⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.CenteredEmbeddings.exists_mem_sub_one_mem_of_ne (O := O) qq
  obtain ⟨ε₀, h₀⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.CenteredEmbeddings.exists_isCenteredAt (L := L) VC hV hloc qq hqc a ha hother
  have huniq : ∀ ε₁ ε₂ : L →ₐ[K] C, _root_.Desingularization.LogResolution.ExistenceOfResolution.CenteredEmbeddings.IsCenteredAt VC qq ε₁ → _root_.Desingularization.LogResolution.ExistenceOfResolution.CenteredEmbeddings.IsCenteredAt VC qq ε₂ → ε₁ = ε₂ :=
    fun ε₁ ε₂ h₁ h₂ => hone ε₁ ε₂ (fun s hs => (h₁ s).mpr hs) (fun s hs => (h₂ s).mpr hs)
  obtain ⟨hprim, hnot⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.CenteredEmbeddings.adjoin_eq_top_and_aeval_derivative_minpoly_not_mem (L := L) VC hV hloc qq a ha hother ⟨ε₀, h₀⟩ huniq
  have hcond := _root_.Desingularization.LogResolution.ExistenceOfResolution.CenteredEmbeddings.aeval_derivative_minpoly_mem_conductor (O := O) (K := K) (L := L) a hprim
  have hintB : IsIntegral O a := Algebra.IsIntegral.isIntegral a
  refine ⟨a, minpoly O a, ha, minpoly.monic hintB, minpoly.aeval O a,
    fun g hg => minpoly.isIntegrallyClosed_dvd hintB hg,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsStandardEtaleGenerator.minpoly_map_residue_eq (L := L) VC hV hloc qq a ha hother ε₀ h₀ huniq hprim, hnot,
    fun b => ⟨1, by rw [pow_one]; exact hcond b⟩⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsStandardEtaleGenerator.StandardEtaleGenerator
