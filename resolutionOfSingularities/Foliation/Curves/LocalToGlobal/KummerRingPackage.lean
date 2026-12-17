import Foliation.Curves.LocalToGlobal.KummerFieldData
import Foliation.Curves.LocalToGlobal.DerivationExtensionKummer
import Foliation.Curves.LocalToGlobal.EssentiallyEtaleFacts

universe u

namespace Foliation.Curves.LocalToGlobal

open IsLocalRing LocalToGlobal Statement.CompleteModels GlobalStep Local.Derivations

theorem mem_overring_of_isIntegral {k K L : Type*} [Field k] [Field K] [Algebra k K] [Field L] [Algebra K L]
    [Algebra k L] [IsScalarTower k K L] (O : Subalgebra k K) (Ot : Subalgebra k L)
    (hOt : ∃ M : Ideal (integralClosure (O.map (IsScalarTower.toAlgHom k K L)) L), M.IsMaximal ∧
      (Ot : Set L) = {x | ∃ a b : integralClosure (O.map (IsScalarTower.toAlgHom k K L)) L, b ∉ M ∧
        x = (a : L) / (b : L)})
    {x : L} (hx : IsIntegral (O.map (IsScalarTower.toAlgHom k K L)) x) : x ∈ Ot := by
  obtain ⟨M, hM, hOt⟩ := hOt
  have : x ∈ (Ot : Set L) := by
    rw [hOt]
    refine ⟨⟨x, hx⟩, 1, fun h => hM.ne_top ((Ideal.eq_top_iff_one M).mpr h), ?_⟩
    simp
  exact this

theorem isNoetherianRing_isIntegrallyClosed_of_isSettingOverPoint {k K : Type u} [Field k] [Field K] [Algebra k K] (w : Desingularization.LogRegularModels.SeminormPoint k K) (A₀ : Subalgebra k K)
    (hA : Desingularization.LogRegularModels.IsAffineChart A₀) (hwR : w.R ∈ Desingularization.LogRegularModels.spec A₀) {Ω E : Type u} [NormedField Ω] [IsUltrametricDist Ω]
    [Algebra k Ω] [Field E] [Algebra k E] (S : StrictHenselianSetting k Ω E) (ι : K →ₐ[k] E) (hB0 : IsSettingOverPoint w A₀ S ι) :
    IsNoetherianRing w.R ∧ IsIntegrallyClosed w.R ∧ (∀ x : K, ∃ a ∈ w.R, ∃ b ∈ w.R, b ≠ 0 ∧ x = a / b) ∧
      ringKrullDim w.R = S.dim ∧ Nonempty (S.localRing ≃ₐ[k] w.R) := by
  obtain ⟨-, -, -, -, -, -, -, -, hpT, hOeq, hOic, hOdim, -, -, -, -, -, -, -, hAeq, hOι, -⟩ := hB0
  have hιinj : Function.Injective ι := ι.toRingHom.injective
  let e0 : S.localRing ≃ₐ[k] w.R :=
    (Subalgebra.equivOfEq _ _ hOι).trans (Subalgebra.equivMapOfInjective w.R ι hιinj).symm
  refine ⟨?_, ?_, ?_, ?_, ⟨e0⟩⟩
  · obtain ⟨p, hp, hR⟩ := hwR
    haveI := hp
    rw [hR]; exact isNoetherianRing_localizationAt A₀ hA p
  · haveI := hOic
    exact IsIntegrallyClosed.of_equiv e0.toRingEquiv
  · have hA0 : ∀ a ∈ A₀, a ∈ w.R := by
      intro a ha
      have h1 : ι a ∈ S.affineRing := by rw [hAeq]; exact ⟨a, ha, rfl⟩
      have h2 : ι a ∈ (S.localRing : Set E) := by
        rw [hOeq]
        refine ⟨⟨ι a, h1⟩, 1, fun h => hpT.ne_top ((Ideal.eq_top_iff_one _).mpr h), ?_⟩
        simp
      have h3 : ι a ∈ w.R.map ι := hOι ▸ h2
      obtain ⟨r, hr, hra⟩ := Subalgebra.mem_map.mp h3
      rw [← hιinj hra]; exact hr
    intro x
    obtain ⟨a, ha, b, hb, hb0, hx⟩ := hA.2.1 x
    exact ⟨a, hA0 a ha, b, hA0 b hb, hb0, hx⟩
  · rw [← ringKrullDim_eq_of_ringEquiv e0.toRingEquiv]; exact hOdim

set_option maxHeartbeats 800000 in

theorem exists_kummerSetting_of_isSettingOverPoint {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K)
    (w : Desingularization.LogRegularModels.SeminormPoint k K) (A₀ : Subalgebra k K) (hA : Desingularization.LogRegularModels.IsAffineChart A₀) (hwR : w.R ∈ Desingularization.LogRegularModels.spec A₀)
    (fπ l : K) {Ω E : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
    (S : StrictHenselianSetting k Ω E) (ι : K →ₐ[k] E) (hB0 : IsSettingOverPoint w A₀ S ι) (hDc : ∀ a : K, S.foliationDerivation (ι a) = ι (l * D a))
    (L : Type u) [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] (P : KummerCoverData k K w.R D l fπ L)
    (h54 : KummerIntegralClosureRegular.{u}) (hEt : FlatUnramifiedOfEssEtaleLocal.{u}) :
      ∃ (r' m : ℕ) (hr : r' ≤ S.dim) (n : Fin S.dim → E) (Osharp : Subalgebra k E) (c0 : Fin S.dim → ℤ) (ρ : E → Ω)
        (api : Fin S.dim → ℕ),
        let S0 : StrictHenselianSetting k Ω E :=
          { S with numRoots := r', rootDegree := m, regularParams := n, kummerNormalization := Osharp, divisorExponent := c0, residueEval := ρ }

        0 < m ∧ (∀ i : Fin S.dim, (i : ℕ) < r' → n i ^ m ∈ S.localRing) ∧ (∀ i : Fin S.dim, (i : ℕ) < r' → n i ≠ 0) ∧
        (Osharp : Set E) =
          {h | h ∈ IntermediateField.adjoin S.functionField {v | ∃ i : Fin S.dim, (i : ℕ) < r' ∧ v = n i} ∧ IsIntegral S.localRing h} ∧
        (∀ l : Fin S.dim, r' ≤ (l : ℕ) → c0 l = 0) ∧

        ∃ (_ : IsRegularLocalRing Osharp), ringKrullDim Osharp = S.dim ∧ IsIntegrallyClosed Osharp ∧
        Module.finrank (ResidueField Osharp) (CotangentSpace Osharp) = S.dim ∧
        ∃ (u : Fin r' → Osharp) (hu : ∀ i, u i ∈ maximalIdeal Osharp),
          (∀ i, (u i : E) = n (Fin.castLE hr i)) ∧
          LinearIndependent (ResidueField Osharp) (fun i => (maximalIdeal Osharp).toCotangent ⟨u i, hu i⟩) ∧

        ∃ (hδ : ∀ x ∈ Osharp, S0.normalizedDerivation x ∈ Osharp), Statement.RankOne.IsLogCanonical k (restrictDerivationToSubalgebra Osharp S0.normalizedDerivation hδ) ∧
          (∃ a : Fin r' → Osharp, ∀ i, restrictDerivationToSubalgebra Osharp S0.normalizedDerivation hδ (u i) = a i * u i) ∧

        ∃ (Ξ : Type u) (_ : AddCommGroup Ξ) (_ : DecidableEq Ξ) (_ : Fintype Ξ) (𝒜 : Ξ → AddSubgroup Osharp)
          (_ : GradedRing 𝒜),
          (∀ χ ≠ 0, ∀ x ∈ 𝒜 χ, x ∈ maximalIdeal Osharp) ∧ (∃ χu : Fin r' → Ξ, ∀ i, u i ∈ 𝒜 (χu i)) ∧
          (∃ ξ : Ξ, ∀ χ, ∀ x ∈ 𝒜 χ, restrictDerivationToSubalgebra Osharp S0.normalizedDerivation hδ x ∈ 𝒜 (χ + ξ)) ∧
          (∀ χ, ∀ x ∈ 𝒜 χ, ∃ c ∈ S.functionField, ∃ b : Fin S.dim → ℤ, (∀ i : Fin S.dim, r' ≤ (i : ℕ) → b i = 0) ∧
            (x : E) = c * ∏ i, n i ^ b i) ∧

        (∀ a ∈ Osharp, ∀ b ∈ Osharp, ρ (a + b) = ρ a + ρ b) ∧
        (∀ a ∈ Osharp, ∀ b ∈ Osharp, ρ (a * b) = ρ a * ρ b) ∧
        (∀ c : k, ρ (algebraMap k E c) = algebraMap k Ω c) ∧
        (∀ h ∈ Osharp, ρ h ∈ S.residueField) ∧ (∀ a ∈ S.residueField, ∃ h ∈ Osharp, ρ h = a) ∧
        (∀ h ∈ Osharp, ρ h = 0 ↔ (h = 0 ∨ h⁻¹ ∉ Osharp)) ∧ (∀ h ∈ S.localRing, ρ h = S.residueMap h) ∧

        (∀ i : Fin S.dim, (i : ℕ) < r' → 0 < api i) ∧ (∀ i : Fin S.dim, r' ≤ (i : ℕ) → api i = 0) ∧
        ι fπ / ∏ i, n i ^ api i ∈ Osharp ∧ ι fπ / ∏ i, n i ^ api i ≠ 0 ∧ (ι fπ / ∏ i, n i ^ api i)⁻¹ ∈ Osharp := by
  classical
  obtain ⟨hRnoeth, hRic, hRfrac, hRdim, ⟨e0⟩⟩ := isNoetherianRing_isIntegrallyClosed_of_isSettingOverPoint w A₀ hA hwR S ι hB0
  haveI : IsLocalRing w.R := pt_isLocalRing w
  haveI := hRnoeth
  haveI := hRic
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  obtain ⟨hregL, hdimL, hicL, hle, hlocal, hess, hcap, hn, hnm, hcrit⟩ := h54 k K w.R hRfrac D l fπ L P
  haveI := hregL

  let OL := w.R.map (IsScalarTower.toAlgHom k K L)
  let OsL := kummerIntegralClosure K OL P.roots
  have hm0 : (P.exponent : L) ≠ 0 := Nat.cast_ne_zero.mpr (by have := P.one_le_exponent; omega)
  have hInt : ∀ x : L, IsIntegral OL x → x ∈ P.normalization := fun x hx => mem_overring_of_isIntegral w.R P.normalization P.normalization_spec hx
  have hμ : ∀ z : L, z ^ P.exponent = 1 → z ∈ P.normalization := by
    intro z hz
    refine hInt z (IsIntegral.of_pow (by have := P.one_le_exponent; omega : 0 < P.exponent) ?_)
    rw [hz]; exact isIntegral_one
  have hminv : (P.exponent : L)⁻¹ ∈ P.normalization := by
    have e1 : (P.exponent : L)⁻¹ = algebraMap k L (P.exponent : k)⁻¹ := by rw [map_inv₀, map_natCast]
    rw [e1]; exact P.normalization.algebraMap_mem _
  have hnm' : ∀ i, ∃ g : K, P.roots i ^ P.exponent = algebraMap K L g := fun i => by
    obtain ⟨g, -, hg⟩ := P.roots_pow_mem i; exact ⟨g, hg⟩
  let H : IsKummerGradingDatum P.exponent P.roots P.inertia OL :=
    { one_le := P.one_le_exponent
      ne_zero := P.roots_ne_zero
      pow_mem_range := hnm'
      fixesRootsOfUnity := fun σ hσ => fixesRootsOfUnity_of_inertia P.exponent P.one_le_exponent P.normalization.toSubring hminv hm0 hμ σ (P.inertia_sub_nonunit σ hσ)
      kummerMonomial_mem_range := fun a ha => (P.monomial_mem_range_iff a).mpr ha
      subset_range_algebraMap := fun x hx => by
        obtain ⟨c, -, rfl⟩ := Subalgebra.mem_map.mp hx
        exact ⟨c, rfl⟩ }
  have HT : IsInertiaOverring P.exponent P.inertia OL P.roots P.normalization := ⟨hle, hμ, P.inertia_sub_nonunit⟩
  haveI : Finite P.inertia := P.inertia_finite
  haveI : Fintype P.inertia := Fintype.ofFinite _
  let rep : KummerGradingGroup H.ne_zero P.inertia → (Fin P.numRoots → ℤ) := fun χ => Quotient.out χ.down
  have hrep : ∀ χ, (QuotientAddGroup.mk (rep χ) : KummerLatticeQuotient H.ne_zero P.inertia) = χ.down := fun χ => Quotient.out_eq _

  haveI hfr : IsFractionRing w.R K := IsFractionRing.of_field (R := w.R) (K := K) (fun z => by
    obtain ⟨a, ha, b, hb, -, rfl⟩ := hRfrac z
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩)
  have hmapK : w.R.map (IsScalarTower.toAlgHom k K K) = w.R := by
    ext x; simp [Subalgebra.mem_map]
  have hOnorm : ∀ c : K, IsIntegral OL (algebraMap K L c) → algebraMap K L c ∈ OL := by
    intro c hc
    have h1 : IsIntegral (w.R.map (IsScalarTower.toAlgHom k K K)) c :=
      (isIntegral_map_iff_of_algHom w.R (Algebra.ofId K L) c).mpr hc
    rw [hmapK] at h1
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp h1
    exact Subalgebra.mem_map.mpr ⟨y, y.2, by rw [← hy]; rfl⟩
  haveI : IsLocalRing OL :=
    (Subalgebra.equivMapOfInjective w.R (IsScalarTower.toAlgHom k K L)
      (algebraMap K L).injective).toRingEquiv.isLocalRing
  have hmL := homogeneous_mem_maximalIdeal_kummerIntegralClosure H hrep hOnorm HT

  haveI : Algebra.IsAlgebraic K L := isAlgebraic_of_adjoin_roots P.one_le_exponent P.roots P.ζ P.hζ.pow_eq_one hnm' P.adjoin_roots_eq_top
  obtain ⟨DL, hDL, -⟩ := existsUnique_derivation_extension_of_algebraic (k := k) (K := K) (L := L) (l • D)
  have hDL' : ∀ a : K, DL (algebraMap K L a) = algebraMap K L (l * D a) := fun a => by rw [hDL]; rfl
  obtain ⟨hθOt, hlogOt, hgoodOt⟩ := P.derivation_extension_spec DL hDL'
  have hcapL : ∀ x, x ∈ OsL.toSubring ↔ x ∈ P.normalization.toSubring ∧ x ∈ IntermediateField.adjoin K (Set.range P.roots) :=
    fun x => ⟨fun hx => ⟨hle hx, (mem_kummerIntegralClosure.mp hx).1⟩, fun ⟨h1, h2⟩ => hcap x h1 h2⟩
  let G : Fin P.numRoots → K := fun i => (hnm' i).choose
  have hGn : ∀ i, P.roots i ^ P.exponent = algebraMap K L (G i) := fun i => (hnm' i).choose_spec
  obtain ⟨hθOs, hlogOs'⟩ := shifted_derivation_preserves_normalization (l • D) DL hDL (by have := P.one_le_exponent; omega) P.roots P.roots_ne_zero G hGn P.derivationExponent
    P.normalization.toSubring OsL.toSubring hθOt hcapL
  have hlogOs := hlogOs' hlogOt
  haveI := P.normalization_isRegular
  have hgoodL := shifted_derivation_isGood hEt OsL P.normalization hle hlocal hess (kummerMonomial P.roots (-P.derivationExponent) • DL) hθOs hθOt hgoodOt
  have hDK : ∀ c : K, ∃ d : K, DL (algebraMap K L c) = algebraMap K L d := fun c => ⟨l * D c, hDL' c⟩
  have hδhom := shifted_derivation_homogeneous_graded H hrep DL hDK P.derivationExponent hθOs
  have hGO : ∀ i, P.roots i ^ P.exponent ∈ OL := fun i => by
    obtain ⟨g, hg, hgn⟩ := P.roots_pow_mem i
    rw [hgn]; exact Subalgebra.mem_map.mpr ⟨g, hg, rfl⟩

  have hliL := linearIndependent_cotangent_of_coeff_mem_maximalIdeal (fun i => (⟨P.roots i, hn i⟩ : OsL)) hnm hcrit
  have hfin : ((Module.finrank (ResidueField OsL) (CotangentSpace OsL) : ℕ) : WithBot ℕ∞) = ringKrullDim OsL :=
    (IsRegularLocalRing.iff_finrank_cotangentSpace (R := OsL)).mp hregL
  have hfinE : Module.finrank (ResidueField OsL) (CotangentSpace OsL) = S.dim := by
    have : ((Module.finrank (ResidueField OsL) (CotangentSpace OsL) : ℕ) : WithBot ℕ∞) = (S.dim : WithBot ℕ∞) := by
      rw [hfin, hdimL, hRdim]
    exact_mod_cast this
  have hr : P.numRoots ≤ S.dim := by
    have := hliL.fintype_card_le_finrank
    rw [Fintype.card_fin, hfinE] at this
    exact this

  obtain ⟨-, -, hAC, -, -, -, -, -, -, -, hOic, -, hres_mem, hres_surj, hres_add, hres_mul, hres_alg, hres_zero,
    hKι, -, hOι, -⟩ := hB0
  letI : Algebra K E := ι.toRingHom.toAlgebra
  haveI : IsScalarTower k K E := IsScalarTower.of_algebraMap_eq (fun c => (ι.commutes c).symm)
  haveI := hAC
  let j : L →ₐ[K] E := IsAlgClosed.lift
  let jk : L →ₐ[k] E := j.restrictScalars k
  have hjinj : Function.Injective j := j.toRingHom.injective
  have hjK : ∀ c : K, j (algebraMap K L c) = ι c := fun c => j.commutes c
  let OsE := OsL.map jk
  let eE : OsL ≃ₐ[k] OsE := Subalgebra.equivMapOfInjective OsL jk hjinj
  have heE : ∀ x : OsL, ((eE x : OsE) : E) = j x := fun x => rfl
  have hmemE : ∀ x : L, x ∈ OsL → j x ∈ OsE := fun x hx => Subalgebra.mem_map.mpr ⟨x, hx, rfl⟩
  have hmemE' : ∀ y : E, y ∈ OsE → ∃ x ∈ OsL, j x = y := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.mp hy; exact ⟨x, hx, rfl⟩
  have hOE : w.R.map (IsScalarTower.toAlgHom k K E) = S.localRing := by
    rw [hOι]; congr 1
  let nE : Fin S.dim → E := fun i => if h : (i : ℕ) < P.numRoots then j (P.roots ⟨i, h⟩) else 1
  let c0E : Fin S.dim → ℤ := fun i => if h : (i : ℕ) < P.numRoots then P.derivationExponent ⟨i, h⟩ else 0
  let apiE : Fin S.dim → ℕ := fun i => if h : (i : ℕ) < P.numRoots then P.uniformizerExponent ⟨i, h⟩ else 0
  have hnE : ∀ i : Fin P.numRoots, nE (Fin.castLE hr i) = j (P.roots i) := fun i => by
    simp only [nE, dif_pos (show ((Fin.castLE hr i : Fin S.dim) : ℕ) < P.numRoots from i.2)]; rfl
  have hc0E : ∀ i : Fin P.numRoots, c0E (Fin.castLE hr i) = P.derivationExponent i := fun i => by
    simp only [c0E, dif_pos (show ((Fin.castLE hr i : Fin S.dim) : ℕ) < P.numRoots from i.2)]; rfl
  have hapiE : ∀ i : Fin P.numRoots, apiE (Fin.castLE hr i) = P.uniformizerExponent i := fun i => by
    simp only [apiE, dif_pos (show ((Fin.castLE hr i : Fin S.dim) : ℕ) < P.numRoots from i.2)]; rfl
  have hprodc0 : ∏ i, nE i ^ (-c0E i) = j (kummerMonomial P.roots (-P.derivationExponent)) := by
    rw [prod_eq_prod_castLE_of_eq_one hr _ (fun i hi => by simp [c0E, show ¬ ((i : ℕ) < P.numRoots) by omega])]
    simp only [hnE, hc0E, kummerMonomial, map_prod, map_zpow₀, Pi.neg_apply]
  have hprodapi : ∏ i, nE i ^ apiE i = j (∏ i, P.roots i ^ P.uniformizerExponent i) := by
    rw [prod_eq_prod_castLE_of_eq_one hr _ (fun i hi => by simp [apiE, show ¬ ((i : ℕ) < P.numRoots) by omega])]
    simp only [hnE, hapiE, map_prod, map_pow]

  have hDcj : ∀ x : L, S.foliationDerivation (j x) = j (DL x) := derivation_eq_of_algHom_of_isAlgebraic j DL S.foliationDerivation (fun c => by
    show S.foliationDerivation (ι c) = _
    rw [hDc, hDL', hjK])
  have hδj : ∀ x : L, ((∏ i, nE i ^ (-c0E i)) • S.foliationDerivation) (j x) = j ((kummerMonomial P.roots (-P.derivationExponent) • DL) x) := by
    intro x
    rw [Derivation.smul_apply, Derivation.smul_apply, smul_eq_mul, smul_eq_mul, hprodc0, hDcj, map_mul]

  have hT : {v | ∃ i : Fin S.dim, (i : ℕ) < P.numRoots ∧ v = nE i} = j '' Set.range P.roots := by
    ext v
    constructor
    · rintro ⟨i, hi, rfl⟩
      refine ⟨P.roots ⟨i, hi⟩, ⟨_, rfl⟩, ?_⟩
      simp only [nE, dif_pos hi]
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨Fin.castLE hr i, i.2, (hnE i).symm⟩
  have hOsE_eq : (OsE : Set E) = {h | h ∈ IntermediateField.adjoin S.functionField
      {v | ∃ i : Fin S.dim, (i : ℕ) < P.numRoots ∧ v = nE i} ∧ IsIntegral S.localRing h} := by
    ext h
    have hadj : h ∈ IntermediateField.adjoin S.functionField {v | ∃ i : Fin S.dim, (i : ℕ) < P.numRoots ∧ v = nE i} ↔
        ∃ x ∈ IntermediateField.adjoin K (Set.range P.roots), j x = h := by
      have h1 := adjoin_intermediateField_eq_adjoin_image S.functionField ι hKι {v | ∃ i : Fin S.dim, (i : ℕ) < P.numRoots ∧ v = nE i}
      have h2 : h ∈ IntermediateField.adjoin S.functionField {v | ∃ i : Fin S.dim, (i : ℕ) < P.numRoots ∧ v = nE i} ↔
          h ∈ IntermediateField.adjoin K {v | ∃ i : Fin S.dim, (i : ℕ) < P.numRoots ∧ v = nE i} := by
        rw [← SetLike.mem_coe, h1, SetLike.mem_coe]
      rw [h2, hT, ← IntermediateField.adjoin_map, IntermediateField.mem_map]
    constructor
    · intro hh
      obtain ⟨x, hx, rfl⟩ := hmemE' h hh
      obtain ⟨hxa, hxi⟩ := mem_kummerIntegralClosure.mp hx
      refine ⟨hadj.mpr ⟨x, hxa, rfl⟩, ?_⟩
      rw [← hOE]; exact (isIntegral_map_iff_of_algHom w.R j x).mp hxi
    · rintro ⟨ha, hi⟩
      obtain ⟨x, hxa, rfl⟩ := hadj.mp ha
      rw [← hOE] at hi
      exact hmemE x (mem_kummerIntegralClosure.mpr ⟨hxa, (isIntegral_map_iff_of_algHom w.R j x).mpr hi⟩)

  letI grL : GradedRing (kummerGradingPiece K OL P.roots rep) := kummerGradedRing H hrep
  haveI hpz : IsLocalRing (kummerGradingPiece K OL P.roots rep 0) := isLocalRing_kummerGradingPiece_zero H hrep hOnorm
  have HR := hasNonunitHomogeneousPowers_kummerGradedRing H hrep HT
  have hOLE : OL.map jk = S.localRing := by
    rw [hOι, Subalgebra.map_map]; congr 1; ext c; exact hjK c
  haveI : IsLocalRing S.localRing := e0.symm.toRingEquiv.isLocalRing
  let ψ : kummerGradingPiece K OL P.roots rep 0 ≃+* S.localRing :=
    (kummerGradingPieceZeroEquiv H hrep hOnorm).trans ((Subalgebra.equivMapOfInjective OL jk hjinj).toRingEquiv.trans
      (Subalgebra.equivOfEq _ _ hOLE).toRingEquiv)
  have hψ : ∀ z : kummerGradingPiece K OL P.roots rep 0, ((ψ z : S.localRing) : E) = j ((z : OsL) : L) := fun z => rfl
  have hjz : ∀ z : kummerGradingPiece K OL P.roots rep 0, j ((z : OsL) : L) ∈ S.localRing := fun z => by rw [← hψ]; exact (ψ z).2
  have hres_m : ∀ z : kummerGradingPiece K OL P.roots rep 0, z ∈ maximalIdeal (kummerGradingPiece K OL P.roots rep 0) ↔
      S.residueMap (j ((z : OsL) : L)) = 0 := by
    intro z
    rw [← ringEquiv_mem_maximalIdeal_iff ψ z, mem_maximalIdeal_iff_inv_not_mem, hψ, hres_zero _ (hjz z)]
  let dec0 : OsL → kummerGradingPiece K OL P.roots rep 0 := fun x => DirectSum.decompose (kummerGradingPiece K OL P.roots rep) x 0
  let ρ : E → Ω := fun y => if h : y ∈ OsE then S.residueMap (j (((dec0 (eE.symm ⟨y, h⟩)) : OsL) : L)) else 0
  have hρ : ∀ x : OsL, ρ (j x) = S.residueMap (j ((dec0 x : OsL) : L)) := by
    intro x
    have hx : j x ∈ OsE := hmemE x x.2
    have e1 : (⟨j x, hx⟩ : OsE) = eE x := Subtype.ext rfl
    simp only [ρ, dif_pos hx, e1, AlgEquiv.symm_apply_apply]
  have hdec_add : ∀ x y : OsL, dec0 (x + y) = dec0 x + dec0 y := fun x y => by
    simp [dec0, DirectSum.decompose_add]
  have hmaxL : ∀ x : OsL, x ∈ maximalIdeal OsL ↔ dec0 x ∈ maximalIdeal (kummerGradingPiece K OL P.roots rep 0) :=
    fun x => mem_maximalIdeal_iff_degreeZero_proj_mem HR x
  have hdec_mem0 : ∀ z : OsL, z ∈ kummerGradingPiece K OL P.roots rep 0 → (dec0 z : OsL) = z := fun z hz => by
    simp only [dec0]; exact DirectSum.decompose_of_mem_same _ hz
  have hdd : ∀ z : OsL, dec0 (dec0 z : OsL) = dec0 z := fun z => Subtype.ext (hdec_mem0 _ (dec0 z).2)
  have h0 : ∀ z : OsL, z - (dec0 z : OsL) ∈ maximalIdeal OsL := by
    intro z
    rw [hmaxL]
    have : dec0 (z - (dec0 z : OsL)) = 0 := by
      have h1 : dec0 (z - (dec0 z : OsL)) = dec0 z - dec0 (dec0 z : OsL) := by
        simp [dec0, DirectSum.decompose_sub]
      rw [h1, hdd, sub_self]
    rw [this]; exact zero_mem _
  have hdec_mul : ∀ x y : OsL, dec0 (x * y) - dec0 x * dec0 y ∈ maximalIdeal (kummerGradingPiece K OL P.roots rep 0) := by
    intro x y
    have hm1 : x * y - (dec0 x : OsL) * (dec0 y : OsL) ∈ maximalIdeal OsL := by
      have : x * y - (dec0 x : OsL) * (dec0 y : OsL) =
          (x - (dec0 x : OsL)) * y + (dec0 x : OsL) * (y - (dec0 y : OsL)) := by ring
      rw [this]
      exact add_mem (Ideal.mul_mem_right _ _ (h0 x)) (Ideal.mul_mem_left _ _ (h0 y))
    rw [hmaxL] at hm1
    have hprod : ((dec0 x : OsL) * (dec0 y : OsL)) ∈ kummerGradingPiece K OL P.roots rep 0 := by
      have := SetLike.mul_mem_graded (dec0 x).2 (dec0 y).2
      rwa [add_zero] at this
    have h2 : dec0 (x * y - (dec0 x : OsL) * (dec0 y : OsL)) = dec0 (x * y) - dec0 x * dec0 y := by
      have h3 : dec0 ((dec0 x : OsL) * (dec0 y : OsL)) = dec0 x * dec0 y :=
        Subtype.ext (hdec_mem0 _ hprod)
      rw [← h3]; simp [dec0, DirectSum.decompose_sub]
    rwa [h2] at hm1
  have hOLle : ∀ x ∈ OL, x ∈ OsL := by
    intro x hx
    obtain ⟨c, -, rfl⟩ := Subalgebra.mem_map.mp hx
    exact mem_kummerIntegralClosure.mpr ⟨IntermediateField.algebraMap_mem _ _, isIntegral_algebraMap (x := (⟨_, hx⟩ : OL))⟩
  haveI hregE : IsRegularLocalRing OsE := IsRegularLocalRing.of_ringEquiv eE.toRingEquiv
  have hρ_O : ∀ h ∈ S.localRing, ρ h = S.residueMap h := by
    intro h hh
    rw [← hOLE] at hh
    obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.mp hh
    have hx0 : (⟨x, hOLle x hx⟩ : OsL) ∈ kummerGradingPiece K OL P.roots rep 0 := (mem_kummerGradingPiece_zero_iff H hrep hOnorm _).mpr hx
    have := hρ ⟨x, hOLle x hx⟩
    rw [hdec_mem0 _ hx0] at this
    exact this
  have hρ_add : ∀ a ∈ OsE, ∀ b ∈ OsE, ρ (a + b) = ρ a + ρ b := by
    intro a ha b hb
    obtain ⟨x, hx, rfl⟩ := hmemE' a ha
    obtain ⟨y, hy, rfl⟩ := hmemE' b hb
    have e1 : j x + j y = j (((⟨x, hx⟩ + ⟨y, hy⟩ : OsL)) : L) := by simp
    rw [e1, hρ, show j x = j ((⟨x, hx⟩ : OsL) : L) from rfl, show j y = j ((⟨y, hy⟩ : OsL) : L) from rfl,
      hρ, hρ, hdec_add]
    rw [show (((dec0 ⟨x, hx⟩ + dec0 ⟨y, hy⟩ : kummerGradingPiece K OL P.roots rep 0) : OsL) : L) =
      ((dec0 ⟨x, hx⟩ : OsL) : L) + ((dec0 ⟨y, hy⟩ : OsL) : L) from rfl, map_add]
    exact hres_add _ (hjz _) _ (hjz _)
  have hρ_mul : ∀ a ∈ OsE, ∀ b ∈ OsE, ρ (a * b) = ρ a * ρ b := by
    intro a ha b hb
    obtain ⟨x, hx, rfl⟩ := hmemE' a ha
    obtain ⟨y, hy, rfl⟩ := hmemE' b hb
    have e1 : j x * j y = j (((⟨x, hx⟩ * ⟨y, hy⟩ : OsL)) : L) := by simp
    rw [e1, hρ, show j x = j ((⟨x, hx⟩ : OsL) : L) from rfl, show j y = j ((⟨y, hy⟩ : OsL) : L) from rfl,
      hρ, hρ]
    set z := dec0 (⟨x, hx⟩ * ⟨y, hy⟩) - dec0 ⟨x, hx⟩ * dec0 ⟨y, hy⟩ with hz
    have hz0 := (hres_m z).mp (hdec_mul _ _)
    have e2 : dec0 (⟨x, hx⟩ * ⟨y, hy⟩) = dec0 ⟨x, hx⟩ * dec0 ⟨y, hy⟩ + z := by rw [hz]; ring
    rw [e2]
    rw [show (((dec0 ⟨x, hx⟩ * dec0 ⟨y, hy⟩ + z : kummerGradingPiece K OL P.roots rep 0) : OsL) : L) =
      ((dec0 ⟨x, hx⟩ : OsL) : L) * ((dec0 ⟨y, hy⟩ : OsL) : L) + ((z : OsL) : L) from rfl, map_add, map_mul]
    rw [hres_add _ (mul_mem (hjz _) (hjz _)) _ (hjz _), hz0, add_zero, hres_mul _ (hjz _) _ (hjz _)]
  have hρ_ker : ∀ h ∈ OsE, ρ h = 0 ↔ (h = 0 ∨ h⁻¹ ∉ OsE) := by
    intro h hh
    obtain ⟨x, hx, rfl⟩ := hmemE' h hh
    rw [show j x = j ((⟨x, hx⟩ : OsL) : L) from rfl, hρ, ← hres_m, ← hmaxL,
      ← ringEquiv_mem_maximalIdeal_iff eE.toRingEquiv, mem_maximalIdeal_iff_inv_not_mem]
    rfl
  have hρ_KT : ∀ h ∈ OsE, ρ h ∈ S.residueField := by
    intro h hh
    obtain ⟨x, hx, rfl⟩ := hmemE' h hh
    rw [show j x = j ((⟨x, hx⟩ : OsL) : L) from rfl, hρ]
    exact hres_mem _ (hjz _)
  have hSO_le : ∀ h ∈ S.localRing, h ∈ OsE := by
    intro h hh
    rw [← hOLE] at hh
    obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.mp hh
    exact hmemE x (hOLle x hx)
  have hρ_onto : ∀ a ∈ S.residueField, ∃ h ∈ OsE, ρ h = a := by
    intro a ha
    obtain ⟨h, hh, hra⟩ := hres_surj a ha
    exact ⟨h, hSO_le h hh, by rw [hρ_O h hh, hra]⟩
  have hρ_alg : ∀ c : k, ρ (algebraMap k E c) = algebraMap k Ω c := fun c => by
    rw [hρ_O _ (S.localRing.algebraMap_mem c), hres_alg]

  have hδE : ∀ y ∈ OsE, ((∏ i, nE i ^ (-c0E i)) • S.foliationDerivation) y ∈ OsE := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hmemE' y hy
    rw [hδj]; exact hmemE _ (hθOs x hx)
  have hrel : ∀ x : OsL, restrictDerivationToSubalgebra OsE ((∏ i, nE i ^ (-c0E i)) • S.foliationDerivation) hδE (eE x) =
      eE (restrictDerivationToSubalgebra OsL (kummerMonomial P.roots (-P.derivationExponent) • DL) hθOs x) := fun x => Subtype.ext (by
    rw [restrictDerivationToSubalgebra_apply, heE, heE, restrictDerivationToSubalgebra_apply]; exact hδj x)
  have hgoodE := isGood_of_algEquiv eE (restrictDerivationToSubalgebra OsL (kummerMonomial P.roots (-P.derivationExponent) • DL) hθOs)
    (restrictDerivationToSubalgebra OsE ((∏ i, nE i ^ (-c0E i)) • S.foliationDerivation) hδE) hrel hgoodL
  let uE : Fin P.numRoots → OsE := fun i => eE ⟨P.roots i, hn i⟩
  have huE : ∀ i, uE i ∈ maximalIdeal OsE := fun i => (ringEquiv_mem_maximalIdeal_iff eE.toRingEquiv _).mpr (hnm i)
  have hu_eqE : ∀ i, (uE i : E) = nE (Fin.castLE hr i) := fun i => by rw [hnE]; rfl
  have hliE := linearIndependent_cotangent_of_coeff_mem_maximalIdeal uE huE (coeff_mem_maximalIdeal_of_ringEquiv eE.toRingEquiv (fun i => (⟨P.roots i, hn i⟩ : OsL)) hcrit)
  choose gL hgL hgLe using hlogOs
  let aE : Fin P.numRoots → OsE := fun i => eE ⟨gL i, hgL i⟩
  have hlogE : ∀ i, restrictDerivationToSubalgebra OsE ((∏ i, nE i ^ (-c0E i)) • S.foliationDerivation) hδE (uE i) = aE i * uE i := by
    intro i
    rw [hrel, ← map_mul]
    congr 1
    apply Subtype.ext
    rw [restrictDerivationToSubalgebra_apply]
    show (kummerMonomial P.roots (-P.derivationExponent) • DL) (P.roots i) = gL i * P.roots i
    rw [hgLe i, mul_comm]
  letI grE : GradedRing (ringEquivMapGrading eE.toRingEquiv (kummerGradingPiece K OL P.roots rep)) :=
    ringEquivGradedRing eE.toRingEquiv (kummerGradingPiece K OL P.roots rep)
  have hmemGr : ∀ χ (x : OsE), x ∈ ringEquivMapGrading eE.toRingEquiv (kummerGradingPiece K OL P.roots rep) χ ↔
      eE.symm x ∈ kummerGradingPiece K OL P.roots rep χ := fun χ x => mem_ringEquivMapGrading _ _ χ x
  have hmE : ∀ χ ≠ 0, ∀ x ∈ ringEquivMapGrading eE.toRingEquiv (kummerGradingPiece K OL P.roots rep) χ,
      x ∈ maximalIdeal OsE := by
    intro χ hχ x hx
    have := hmL χ hχ _ ((hmemGr χ x).mp hx)
    rw [← ringEquiv_mem_maximalIdeal_iff eE.toRingEquiv] at this
    simpa using this
  let χuE : Fin P.numRoots → KummerGradingGroup H.ne_zero P.inertia := fun i => ULift.up (QuotientAddGroup.mk (Pi.single i 1))
  have hχu : ∀ i, uE i ∈ ringEquivMapGrading eE.toRingEquiv (kummerGradingPiece K OL P.roots rep) (χuE i) := by
    intro i
    rw [hmemGr]
    simpa [uE] using root_mem_piece H hrep hGO i
  let ξE : KummerGradingGroup H.ne_zero P.inertia := ULift.up (QuotientAddGroup.mk (-P.derivationExponent))
  have hξE : ∀ χ, ∀ x ∈ ringEquivMapGrading eE.toRingEquiv (kummerGradingPiece K OL P.roots rep) χ,
      restrictDerivationToSubalgebra OsE ((∏ i, nE i ^ (-c0E i)) • S.foliationDerivation) hδE x ∈
        ringEquivMapGrading eE.toRingEquiv (kummerGradingPiece K OL P.roots rep) (χ + ξE) := by
    intro χ x hx
    have hy := (hmemGr χ x).mp hx
    have h1 := hδhom χ _ hy
    rw [hmemGr]
    have : x = eE (eE.symm x) := (AlgEquiv.apply_symm_apply eE x).symm
    rw [this, hrel, AlgEquiv.symm_apply_apply]
    exact h1
  have h𝒜E : ∀ χ, ∀ x ∈ ringEquivMapGrading eE.toRingEquiv (kummerGradingPiece K OL P.roots rep) χ,
      ∃ c ∈ S.functionField, ∃ b : Fin S.dim → ℤ, (∀ i : Fin S.dim, P.numRoots ≤ (i : ℕ) → b i = 0) ∧
        (x : E) = c * ∏ i, nE i ^ b i := by
    intro χ x hx
    obtain ⟨cK, hcK⟩ := (hmemGr χ x).mp hx
    refine ⟨ι cK, (hKι _).mpr ⟨cK, rfl⟩, fun i => if h : (i : ℕ) < P.numRoots then rep χ ⟨i, h⟩ else 0,
      fun i hi => by simp [show ¬ ((i : ℕ) < P.numRoots) by omega], ?_⟩
    have hx' : (x : E) = j ((eE.symm x : OsL) : L) := by
      rw [← heE, AlgEquiv.apply_symm_apply]
    rw [hx', hcK, map_mul, hjK]
    congr 1
    rw [prod_eq_prod_castLE_of_eq_one hr _ (fun i hi => by simp [show ¬ ((i : ℕ) < P.numRoots) by omega])]
    simp only [kummerMonomial, map_prod, map_zpow₀, hnE]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [dif_pos (show ((Fin.castLE hr i : Fin S.dim) : ℕ) < P.numRoots from i.2)]
    rfl

  obtain ⟨u, huOt, hu0, huinv, hfπ⟩ := P.uniformizer_eq_unit_mul
  have hpne : ∏ i, P.roots i ^ P.uniformizerExponent i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (P.roots_ne_zero i)
  have hu_eq : u = algebraMap K L fπ / ∏ i, P.roots i ^ P.uniformizerExponent i := by rw [hfπ, mul_div_cancel_right₀ _ hpne]
  have hnadj : ∀ i, P.roots i ∈ IntermediateField.adjoin K (Set.range P.roots) :=
    fun i => IntermediateField.subset_adjoin K _ (Set.mem_range_self i)
  have hu_adj : u ∈ IntermediateField.adjoin K (Set.range P.roots) := by
    rw [hu_eq]
    exact div_mem (IntermediateField.algebraMap_mem _ _) (prod_mem fun i _ => pow_mem (hnadj i) _)
  have huOs : u ∈ OsL := hcap u huOt hu_adj
  have huinvOs : u⁻¹ ∈ OsL := hcap u⁻¹ huinv (inv_mem hu_adj)
  have hvE : ι fπ / ∏ i, nE i ^ apiE i = j u := by
    rw [hprodapi, ← hjK, hfπ, map_mul, mul_div_cancel_right₀ _ ((map_ne_zero j).mpr hpne)]
  have hGE : ∀ i : Fin S.dim, (i : ℕ) < P.numRoots → nE i ^ P.exponent ∈ S.localRing := by
    intro i hi
    obtain ⟨g, hg, hgn⟩ := P.roots_pow_mem ⟨i, hi⟩
    simp only [nE, dif_pos hi]
    rw [← map_pow, hgn, hjK, hOι]
    exact Subalgebra.mem_map.mpr ⟨g, hg, rfl⟩
  have hneE : ∀ i : Fin S.dim, (i : ℕ) < P.numRoots → nE i ≠ 0 := by
    intro i hi
    simp only [nE, dif_pos hi]
    exact (map_ne_zero j).mpr (P.roots_ne_zero _)
  have hdimE : ringKrullDim OsE = S.dim := by
    rw [← ringKrullDim_eq_of_ringEquiv eE.toRingEquiv, hdimL, hRdim]
  haveI := hicL
  have hicE : IsIntegrallyClosed OsE := IsIntegrallyClosed.of_equiv eE.toRingEquiv
  have hfinE2 : Module.finrank (ResidueField OsE) (CotangentSpace OsE) = S.dim := by
    have h1 := (IsRegularLocalRing.iff_finrank_cotangentSpace (R := OsE)).mp hregE
    rw [hdimE] at h1
    exact_mod_cast h1
  refine ⟨P.numRoots, P.exponent, hr, nE, OsE, c0E, ρ, apiE, ?_⟩
  intro S0
  exact ⟨by have := P.one_le_exponent; omega, hGE, hneE, hOsE_eq,
    fun l hl => by simp [c0E, show ¬ ((l : ℕ) < P.numRoots) by omega],
    hregE, hdimE, hicE, hfinE2, uE, huE, hu_eqE, hliE, hδE, hgoodE, ⟨aE, hlogE⟩,
    KummerGradingGroup H.ne_zero P.inertia, inferInstance, inferInstance, instFintypeKummerGradingGroup H,
    ringEquivMapGrading eE.toRingEquiv (kummerGradingPiece K OL P.roots rep), grE, hmE, ⟨χuE, hχu⟩, ⟨ξE, hξE⟩, h𝒜E,
    hρ_add, hρ_mul, hρ_alg, hρ_KT, hρ_onto, hρ_ker, hρ_O,
    fun i hi => by simp only [apiE, dif_pos hi]; exact P.uniformizerExponent_pos _,
    fun i hi => by simp [apiE, show ¬ ((i : ℕ) < P.numRoots) by omega],
    by rw [hvE]; exact hmemE u huOs,
    by rw [hvE]; exact (map_ne_zero j).mpr hu0,
    by rw [hvE, ← map_inv₀]; exact hmemE _ huinvOs⟩

theorem gradedNormalizationExists_of_existsPostGluingState (hpost : ExistsPostGluingState.{u}) (h54 : KummerIntegralClosureRegular.{u}) (hEt : FlatUnramifiedOfEssEtaleLocal.{u}) : GradedNormalizationExists.{u} := by
  intro k K _ _ _ _ D hD sX AX hc hs W hWA hW β hβ hcos w hw hVG A₀ fπ l hA hAW hcen hwR hf hf0 hpull hgen
    Ω E _ _ _ _ _ S ι hB0 hDc
  obtain ⟨L, _, _, _, _, ⟨P⟩⟩ :=
    hpost k K D hD sX AX hc hs W hWA hW β hβ hcos w hw hVG A₀ fπ l hA hAW hcen hwR hf hf0 hpull hgen
  exact exists_kummerSetting_of_isSettingOverPoint D w A₀ hA hwR fπ l S ι hB0 hDc L P h54 hEt

theorem existsKummerNormalizedSetting_of_existsPostGluingState_of_flatUnramifiedOfEssEtaleLocal (hpost : ExistsPostGluingState.{u}) (h54 : KummerIntegralClosureRegular.{u}) (hEt : FlatUnramifiedOfEssEtaleLocal.{u}) : ExistsKummerNormalizedSetting.{u} :=
  existsKummerNormalizedSetting_of_gradedNormalizationExists (gradedNormalizationExists_of_existsPostGluingState hpost h54 hEt)

theorem existsKummerNormalizedSetting_of_existsPostGluingState' (hpost : ExistsPostGluingState.{u}) (h54 : KummerIntegralClosureRegular.{u}) : ExistsKummerNormalizedSetting.{u} :=
  existsKummerNormalizedSetting_of_existsPostGluingState_of_flatUnramifiedOfEssEtaleLocal hpost h54 flatUnramifiedOfEssEtaleLocal

end Foliation.Curves.LocalToGlobal
