import Together.Embedded.Fitting.Sheaf
import Together.Embedded.Fitting.Codim
import Together.Embedded.ELeaves
import Together.Embedded.FactorLemma

open AlgebraicGeometry CategoryTheory TopologicalSpace Matrix

universe u

namespace Together.Embedded

open Desingularization

theorem minorsIdeal_exists_le_of_iInf_le {R : Type*} [CommRing R] {s : Set (Ideal R)}
    (hs : s.Finite) {P : Ideal R} (hP : P.IsPrime) (h : (⨅ q ∈ s, q) ≤ P) : ∃ q ∈ s, q ≤ P := by
  classical
  by_contra hne
  push Not at hne
  have hex : ∀ q : s, ∃ a ∈ (q : Ideal R), a ∉ P := fun q => SetLike.not_le_iff_exists.mp (hne q q.2)
  choose a ha hna using hex
  haveI := hs.fintype
  have hmem : (∏ q : s, a q) ∈ ⨅ q ∈ s, q := by
    refine Submodule.mem_iInf _ |>.mpr fun q => Submodule.mem_iInf _ |>.mpr fun hq => ?_
    rw [← Finset.mul_prod_erase Finset.univ a (Finset.mem_univ ⟨q, hq⟩)]
    exact Ideal.mul_mem_right _ _ (ha ⟨q, hq⟩)
  have hmemP := h hmem
  haveI := hP
  rcases Ideal.IsPrime.prod_mem_iff.mp hmemP with ⟨q, -, hq⟩
  exact hna q hq

theorem minorsIdeal_exists_fin_span_eq_of_card_le {B ι : Type*} [CommRing B] (v : ι → B)
    (T : Finset ι) {c : ℕ} (hc : T.card ≤ c) :
    ∃ f : Fin c → B, Ideal.span (Set.range f) = Ideal.span (v '' (T : Set ι)) := by
  classical
  let e := T.equivFin
  refine ⟨fun j => if h : (j : ℕ) < T.card then v (e.symm ⟨j, h⟩) else 0, le_antisymm ?_ ?_⟩
  · rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    dsimp only
    split_ifs with h
    · exact Ideal.subset_span ⟨_, (e.symm ⟨j, h⟩).2, rfl⟩
    · exact Ideal.zero_mem _
  · rw [Ideal.span_le]
    rintro _ ⟨i, hi, rfl⟩
    refine Ideal.subset_span ⟨⟨(e ⟨i, hi⟩ : ℕ), lt_of_lt_of_le (e ⟨i, hi⟩).2 hc⟩, ?_⟩
    have h : ((e ⟨i, hi⟩ : Fin T.card) : ℕ) < T.card := (e ⟨i, hi⟩).2
    simp only [dif_pos h, Fin.eta, Equiv.symm_apply_apply]

theorem minorsIdeal_ideal_prod {M : Scheme.{u}} {ι : Type*} (s : Finset ι)
    (F : ι → M.IdealSheafData) (U : M.affineOpens) :
    (∏ i ∈ s, F i).ideal U = ∏ i ∈ s, (F i).ideal U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Scheme.IdealSheafData.ideal_mul, Pi.mul_apply,
      ih]

theorem minorsIdeal_map_prod {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {ι : Type*}
    (s : Finset ι) (J : ι → Ideal R) : (∏ i ∈ s, J i).map f = ∏ i ∈ s, (J i).map f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Ideal.one_eq_top]; exact Ideal.map_top f
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, Ideal.map_mul, ih]

variable {M : Scheme.{u}} {X : Closeds M}

noncomputable def extIdeal (U : M.affineOpens) (J : Ideal Γ(M, U.1)) : M.IdealSheafData :=
  (Scheme.IdealSheafData.ofIdealTop (J.map (Scheme.ΓSpecIso Γ(M, U.1)).inv.hom)).map U.2.fromSpec

theorem ideal_extIdeal [QuasiSeparatedSpace M] (U : M.affineOpens) (J : Ideal Γ(M, U.1)) :
    (extIdeal U J).ideal U = J := by
  have H : IsAffineOpen (U.2.fromSpec ⁻¹ᵁ U.1) := by
    rw [U.2.fromSpec_preimage_self]; exact isAffineOpen_top _
  rw [extIdeal, Scheme.IdealSheafData.ideal_map _ _ _ H,
    Scheme.IdealSheafData.ofIdealTop_ideal, U.2.fromSpec_app_self, CommRingCat.hom_comp,
    ← Ideal.comap_comap]
  have hr : (Spec Γ(M, U.1)).presheaf.map (homOfLE le_top : U.2.fromSpec ⁻¹ᵁ U.1 ⟶ ⊤).op =
      (Spec Γ(M, U.1)).presheaf.map (eqToHom U.2.fromSpec_preimage_self).op := by
    congr 1
  rw [hr, Ideal.comap_map_of_bijective _ (ConcreteCategory.bijective_of_isIso _),
    Ideal.comap_map_of_bijective _ (ConcreteCategory.bijective_of_isIso _)]

theorem coe_support_extIdeal [QuasiSeparatedSpace M] (U : M.affineOpens) (J : Ideal Γ(M, U.1)) :
    ((extIdeal U J).support : Set M) = closure (U.2.fromSpec '' {y | J ≤ y.asIdeal}) := by
  rw [extIdeal, Scheme.IdealSheafData.support_map, Closeds.coe_closure,
    Scheme.IdealSheafData.coe_support_ofIdealTop, zeroLocus_map_ΓSpecIso_inv]

noncomputable def minorsLocal (D : FittingData M X) (α : D.ι) : Ideal Γ(M, (D.U α).1) :=
  (Scheme.IdealSheafData.vanishingIdeal X).ideal (D.U α) ⊔
    ⨆ q ∈ ((Scheme.IdealSheafData.vanishingIdeal X).ideal (D.U α)).minimalPrimes,
      minorsIdeal (D.Λ α) (D.m α - q.height.toNat) *
        ⨅ q' ∈ ((Scheme.IdealSheafData.vanishingIdeal X).ideal (D.U α)).minimalPrimes \ {q}, q'

noncomputable def minorsSheaf (D : FittingData M X) : M.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal X ⊔ ∏ α, extIdeal (D.U α) (minorsLocal D α)

theorem vanishingIdeal_le_minorsSheaf (D : FittingData M X) :
    Scheme.IdealSheafData.vanishingIdeal X ≤ minorsSheaf D := le_sup_left

theorem support_extIdeal_minorsLocal_subset [IsNoetherian M] (D : FittingData M X)
    (E Z : Closeds M) (hreg : IsRegular M)
    (hgood : ∀ x ∈ (X : Set M), x ∉ (Z : Set M) → GoodAt E X x) (α : D.ι) :
    ((extIdeal (D.U α) (minorsLocal D α)).support : Set M) ⊆ Z := by
  have hU : IsAffineOpen (D.U α).1 := (D.U α).2
  haveI := IsLocallyNoetherian.component_noetherian (D.U α)
  rw [coe_support_extIdeal]
  refine closure_minimal ?_ Z.2
  rintro _ ⟨y, hy, rfl⟩
  change hU.fromSpec y ∈ (Z : Set M)
  generalize hx : hU.fromSpec y = x
  have hxU : x ∈ (D.U α).1 := by
    have := hU.range_fromSpec.subset ⟨y, rfl⟩
    rw [← hx]; exact this
  have hy' : hU.primeIdealOf ⟨x, hxU⟩ = y :=
    hU.fromSpec.isOpenEmbedding.injective (by rw [hU.fromSpec_primeIdealOf, hx])
  have hΦ : minorsLocal D α ≤ y.asIdeal := hy
  have mem_of_le : ∀ S : Closeds M,
      (Scheme.IdealSheafData.vanishingIdeal S).ideal (D.U α) ≤ y.asIdeal → x ∈ (S : Set M) := by
    intro S hS
    rw [Scheme.IdealSheafData.vanishingIdeal_ideal] at hS
    have hcl : IsClosed (X := PrimeSpectrum Γ(M, (D.U α).1)) (hU.fromSpec ⁻¹' (S : Set M)) :=
      S.2.preimage hU.fromSpec.continuous
    obtain ⟨J, hJ⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).mp hcl
    have hJle : J ≤ y.asIdeal := by
      refine le_trans ?_ hS
      rw [hJ, PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical]
      exact Ideal.le_radical
    have h3 : (y : PrimeSpectrum Γ(M, (D.U α).1)) ∈ PrimeSpectrum.zeroLocus (J : Set _) :=
      (PrimeSpectrum.mem_zeroLocus _ _).mpr hJle
    rw [← hJ] at h3
    rw [← hx]
    exact h3
  have hxX : x ∈ (X : Set M) := mem_of_le X (le_trans le_sup_left hΦ)
  subst hy'
  by_contra hxZ
  obtain ⟨U', hxU', n, f, S, T, -, hf, -, hXU'⟩ := hgood x hxX hxZ
  haveI : IsRegularLocalRing (M.presheaf.stalk x) := hreg x
  letI := TopCat.Presheaf.algebra_section_stalk M.presheaf ⟨x, hxU⟩
  haveI := hU.isLocalization_stalk ⟨x, hxU⟩
  set I := (Scheme.IdealSheafData.vanishingIdeal X).ideal (D.U α) with hIdef
  have hIx1 : idealAt (Scheme.IdealSheafData.vanishingIdeal X) x =
      Ideal.span ((fun i => M.presheaf.germ U'.1 x hxU' (f i)) '' (T : Set (Fin n))) := by
    rw [idealAt_eq_map_germ _ U' x hxU', hXU', Ideal.map_span, Set.image_image]
  have hIx2 : idealAt (Scheme.IdealSheafData.vanishingIdeal X) x =
      I.map (algebraMap Γ(M, (D.U α).1) (M.presheaf.stalk x)) :=
    idealAt_eq_map_germ _ (D.U α) x hxU
  obtain ⟨hprime, hcard⟩ := span_rsop_isPrime_and_card_le_height hf T
  haveI : (I.map (algebraMap Γ(M, (D.U α).1) (M.presheaf.stalk x))).IsPrime := by
    rw [← hIx2, hIx1]; exact hprime
  obtain ⟨hq0min, -, huniq, hq0ht⟩ :=
    unique_minimalPrime_of_isPrime_map (B := M.presheaf.stalk x) (hU.primeIdealOf ⟨x, hxU⟩).asIdeal I
  set q0 := (I.map (algebraMap Γ(M, (D.U α).1) (M.presheaf.stalk x))).under Γ(M, (D.U α).1)
    with hq0def
  have hK : ¬ (⨅ q' ∈ I.minimalPrimes \ {q0}, q') ≤ (hU.primeIdealOf ⟨x, hxU⟩).asIdeal := by
    intro hle
    obtain ⟨q', hq', hq'le⟩ := minorsIdeal_exists_le_of_iInf_le
      ((I.finite_minimalPrimes_of_isNoetherianRing).diff) (hU.primeIdealOf ⟨x, hxU⟩).isPrime hle
    exact hq'.2 (huniq q' hq'.1 hq'le)
  have hq0ne : q0 ≠ ⊤ := (hq0min.1.1).ne_top
  have hfin : q0.height ≠ ⊤ := (Ideal.height_lt_top hq0ne).ne
  have hc : T.card ≤ q0.height.toNat := by
    have h1 : (T.card : ℕ∞) ≤ q0.height := by
      rw [hq0ht, ← hIx2, hIx1]; exact hcard
    rw [← ENat.coe_toNat hfin] at h1
    exact_mod_cast h1
  obtain ⟨f', hf'⟩ := minorsIdeal_exists_fin_span_eq_of_card_le
    (fun i => M.presheaf.germ U'.1 x hxU' (f i)) T hc
  have hF : ¬ minorsIdeal (D.Λ α) (D.m α - q0.height.toNat) ≤ (hU.primeIdealOf ⟨x, hxU⟩).asIdeal := by
    refine minorsIdeal_not_le_of_isLocalization (B := M.presheaf.stalk x) _ (D.g α) (D.Λ α)
      (D.span_Λ α) f' ?_
    rw [hf', ← hIx1, hIx2, hIdef, D.span_g α, Ideal.map_span, ← Set.range_comp]
  have hprod : minorsIdeal (D.Λ α) (D.m α - q0.height.toNat) * (⨅ q' ∈ I.minimalPrimes \ {q0}, q') ≤
      (hU.primeIdealOf ⟨x, hxU⟩).asIdeal := by
    refine le_trans ?_ hΦ
    refine le_trans ?_ le_sup_right
    exact le_iSup₂_of_le (f := fun q (_ : q ∈ I.minimalPrimes) =>
      minorsIdeal (D.Λ α) (D.m α - q.height.toNat) * ⨅ q' ∈ I.minimalPrimes \ {q}, q') q0 hq0min le_rfl
  rcases (Ideal.IsPrime.mul_le (hU.primeIdealOf ⟨x, hxU⟩).isPrime).mp hprod with h1 | h2
  · exact hF h1
  · exact hK h2

theorem support_minorsSheaf_subset [IsNoetherian M] (D : FittingData M X) (E Z : Closeds M)
    (hreg : IsRegular M) (hgood : ∀ x ∈ (X : Set M), x ∉ (Z : Set M) → GoodAt E X x) :
    ((minorsSheaf D).support : Set M) ⊆ Z := by
  intro x hx
  rw [minorsSheaf, Scheme.IdealSheafData.support_sup, Closeds.coe_inf] at hx
  refine (Finset.prod_induction _ (fun J : M.IdealSheafData => (J.support : Set M) ⊆ Z) ?_ ?_ ?_) hx.2
  · intro a b ha hb
    rw [Scheme.IdealSheafData.support_mul]
    exact Set.union_subset ha hb
  · show ((⊤ : M.IdealSheafData).support : Set M) ⊆ Z
    rw [Scheme.IdealSheafData.support_top]
    exact Set.empty_subset _
  · intro α _
    exact support_extIdeal_minorsLocal_subset D E Z hreg hgood α

end Together.Embedded
