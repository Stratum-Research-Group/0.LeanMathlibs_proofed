import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.PMonomialApproximation
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.TaylorReparametrizationDeterminant
namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.PIndependentReparametrization

open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness IsLocalRing Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.LogResolution.BirationalAlgebra.LogCharts Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing Desingularization.LogResolution.BirationalAlgebra.LogCharts.GoodLogCharts Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonomialMatrix
  Desingularization.LogResolution.Patching.ResolutionConditions MvPowerSeries

universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_logCoordinatesFFinite_reparametrization {p : ℕ} [hp : Fact p.Prime] [CharP k p] (π : Desingularization.LogRegularModels.IdealSheaf k K) (A : Subalgebra k K) (r c d : ℕ)
    (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) (W : Fin d → K) (a₀ : Fin r → ℤ)
    (hA : A.FG) (hfg : Q.FG) (hsat : ∀ a, ∀ n : ℕ, 0 < n → n • a ∈ Q → a ∈ Q)
    (hgen : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤) (hPA : monomialSubalgebra (k := k) e Q y W ≤ A)
    (hLG : IsGeneratedByPthPowersAndMonomials A e Q y W) (hdim : HasPDegree (ringExpChar K) K (r + c + d)) (ha₀ : a₀ ∈ Q)
    (hord : ∀ a ∈ Q, ∃ n : ℕ, n • a₀ - a ∈ Q) (hrad : ∀ R ∈ Desingularization.LogRegularModels.spec A, Desingularization.LogRegularModels.radical R (π R) = Desingularization.LogRegularModels.radical R {laurentMonomial e a₀})
    (R : Subalgebra k K) (hR : R ∈ Desingularization.LogRegularModels.spec A) :
    ∃ (C : LogCoordinatesFFinite R (π R)) (φ : (Fin r → ℤ) →+ (Fin C.r → ℤ)), Function.Surjective φ ∧ C.Q = Q.map φ ∧
      (∀ a ∈ Q, φ a = 0 ↔ Desingularization.LogRegularModels.IsUnitIn R (laurentMonomial e a)) ∧ (∀ a, Desingularization.LogRegularModels.IsUnitIn R (laurentMonomial e a / laurentMonomial C.e (φ a))) ∧
      ((∀ D : Derivation (Desingularization.LogResolution.primeSubfield k) K K, (∀ i, D (e i : K) = 0) → (∀ i, D (y i) = 0) →
          (∀ i, D (W i) = 0) → D = 0) →
        (∀ τ : K →ₐ[Desingularization.LogResolution.primeSubfield k] MvPowerSeries (Fin r ⊕ Fin c ⊕ Fin d) K, IsLogTaylorMap (k := k) e y W 1 τ →
          ∀ f ∈ A, CoeffsIn (A : Set K) (τ f)) →
        ∀ τ τ', IsLogTaylorMap (k := k) e y W 1 τ → IsLogTaylorMap (k := k) C.e C.y C.W 1 τ' →
          ∃ cc : (Fin C.r ⊕ Fin C.c ⊕ Fin C.d) → MvPowerSeries (Fin r ⊕ Fin c ⊕ Fin d) K,
            Desingularization.LogResolution.BirationalAlgebra.LogCharts.IsReparametrization R cc ∧ ∀ f, τ f = subst cc (τ' f)) := by
  classical
  obtain ⟨P, hP, rfl⟩ := hR
  have : IsLocalRing (Desingularization.LogRegularModels.localizationAt A P) := Desingularization.LogResolution.BirationalAlgebra.LocalSubrings.isLocalSubring_iff_isLocalRing.1 (Desingularization.LogResolution.BirationalAlgebra.LocalSubrings.isLocalSubring_localizationAt hP)
  have : IsNoetherianRing (Desingularization.LogRegularModels.localizationAt A P) := by
    have : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 hA
    have hNA : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
    let _ : Algebra A (Desingularization.LogRegularModels.localizationAt A P) := (Subalgebra.inclusion (Desingularization.LogResolution.Patching.ResolutionConditions.le_localizationAt A P)).toRingHom.toAlgebra
    have hL : IsLocalization P.primeCompl (Desingularization.LogRegularModels.localizationAt A P) := Desingularization.LogResolution.BirationalAlgebra.LocalSubrings.isLocalizationAtPrime_localizationAt hP (Desingularization.LogResolution.Patching.ResolutionConditions.le_localizationAt A P)
    exact IsLocalization.isNoetherianRing P.primeCompl _ hNA
  have : CharP (Desingularization.LogRegularModels.localizationAt A P) p := charP_of_injective_algebraMap (algebraMap k (Desingularization.LogRegularModels.localizationAt A P)).injective p
  have hAR : A ≤ Desingularization.LogRegularModels.localizationAt A P := Desingularization.LogResolution.Patching.ResolutionConditions.le_localizationAt A P
  have hmonoR : ∀ a ∈ Q, laurentMonomial e a ∈ Desingularization.LogRegularModels.localizationAt A P := fun a ha =>
    hAR (hPA (Algebra.subset_adjoin (Or.inl (Or.inl ⟨a, ha, rfl⟩))))
  let F : Set (Fin r → ℤ) := {a | a ∈ Q ∧ Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt A P) (laurentMonomial e a)}
  obtain ⟨r', φ, b, hsurj, hb, hker, hdiff, hsat', hgen', hfg'⟩ := exists_free_quotient_of_face Q hfg hsat hgen F
    (fun a ha => ha.1) ⟨Q.zero_mem, by rw [laurentMonomial_zero]; exact isUnitIn_one _⟩
    (fun a ha b hb => ⟨Q.add_mem ha.1 hb.1, by rw [laurentMonomial_add]; exact isUnitIn_mul ha.2 hb.2⟩)
    (fun a ha b hb hab => ⟨ha, isUnitIn_left_of_mul (hmonoR a ha) (hmonoR b hb) (by rw [← laurentMonomial_add]; exact hab.2)⟩)
  have hker' : ∀ a ∈ Q, φ a = 0 ↔ Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt A P) (laurentMonomial e a) := fun a ha =>
    (hker a ha).trans ⟨fun h => h.2, fun h => ⟨ha, h⟩⟩
  have hunit : ∀ a, Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt A P) (laurentMonomial e a / laurentMonomial e (∑ j, φ a j • b j)) := by
    intro a
    obtain ⟨f₁, h₁, f₂, h₂, he⟩ := hdiff a
    rw [← laurentMonomial_sub, he, laurentMonomial_sub]
    exact isUnitIn_div h₁.2 h₂.2
  let e' : Fin r' → Kˣ := fun j => ∏ i, e i ^ b j i
  have hunit' : ∀ a, Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt A P) (laurentMonomial e a / laurentMonomial e' (φ a)) := fun a => by
    rw [laurentMonomial_prod_zpow]; exact hunit a
  obtain ⟨sg, g, Pinv, eb, hg0, hgspan, hPinv⟩ := Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonomialMatrix.exists_ker_generators_with_rightInverse φ b hb
  have hgU : ∀ l, Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt A P) (laurentMonomial e (g l)) := by
    intro l
    obtain ⟨f₁, h₁, f₂, h₂, he⟩ := hdiff (g l)
    rw [hg0 l] at he
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, sub_zero] at he
    rw [he, laurentMonomial_sub]; exact isUnitIn_div h₁.2 h₂.2
  have hspan : ∀ a ∈ Q, Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt A P) (laurentMonomial e a) → ∃ m : Fin sg → ℤ, a = ∑ l, m l • g l :=
    fun a ha hu => hgspan a ((hker' a ha).2 hu)
  have hyR : ∀ i, y i ∈ Desingularization.LogRegularModels.localizationAt A P := fun i => hAR (hPA (Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))))
  have hWR : ∀ i, W i ∈ Desingularization.LogRegularModels.localizationAt A P := fun i => hAR (hPA (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)))
  let zK : Fin sg ⊕ Fin c ⊕ Fin d → K := Sum.elim (fun l => laurentMonomial e (g l)) (Sum.elim y W)
  have hzK : ∀ j, zK j ∈ Desingularization.LogRegularModels.localizationAt A P := by
    rintro (l | i | i)
    · exact (hgU l).1
    · exact hyR i
    · exact hWR i
  let z : Fin sg ⊕ Fin c ⊕ Fin d → Desingularization.LogRegularModels.localizationAt A P := fun j => ⟨zK j, hzK j⟩
  let Igen : Set (Desingularization.LogRegularModels.localizationAt A P) := {x | ∃ a ∈ Q, ¬ Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt A P) (laurentMonomial e a) ∧ (x : K) = laurentMonomial e a}
  let I : Ideal (Desingularization.LogRegularModels.localizationAt A P) := Ideal.span Igen
  have hIm : I ≤ maximalIdeal (Desingularization.LogRegularModels.localizationAt A P) := by
    refine Ideal.span_le.2 ?_
    rintro x ⟨a, ha, hnu, hx⟩
    exact (coe_mem_nonUnits_iff x).1 ⟨x.2, by rw [hx]; exact hnu⟩
  have hItop : I ≠ ⊤ := fun h => (maximalIdeal.isMaximal (Desingularization.LogRegularModels.localizationAt A P)).ne_top (top_le_iff.1 (h ▸ hIm))
  have hgenI := exists_sum_pMonomial_sub_mem hP hLG g hgU hspan hmonoR z (fun j => rfl) I hItop
    (fun a ha hnu => Ideal.subset_span ⟨a, ha, hnu, rfl⟩)
  obtain ⟨S, bb, resgen, resind, hbm, hmax⟩ := exists_subset_pMonomial_basis_mod_maximalIdeal I hIm z hgenI
  let ιc := {j : Fin sg ⊕ Fin c ⊕ Fin d // j ∉ S}
  let c' := Fintype.card ιc
  let d' := Fintype.card S
  let eqc : ιc ≃ Fin c' := Fintype.equivFin ιc
  let eqd : S ≃ Fin d' := Fintype.equivFin S
  let zS : S → Desingularization.LogRegularModels.localizationAt A P := fun i => z i
  let yR : (Fin sg ⊕ Fin c ⊕ Fin d) → Desingularization.LogRegularModels.localizationAt A P := fun j => z j - ∑ J, pMonomial p zS J * bb j J ^ p
  let y' : Fin c' → K := fun k => (yR (eqc.symm k) : K)
  let W' : Fin d' → K := fun k => (z (eqd.symm k) : K)
  have hcard : r' + c' + d' = r + c + d := by
    have h1 := Fintype.card_congr (Equiv.sumCompl (fun j : Fin sg ⊕ Fin c ⊕ Fin d => j ∈ S))
    have h2 := Fintype.card_congr eb
    simp only [Fintype.card_sum, Fintype.card_fin] at h1 h2
    have h3 : Fintype.card {j // j ∈ S} = d' := Fintype.card_congr (Equiv.refl _)
    have h4 : Fintype.card {j // j ∉ S} = c' := Fintype.card_congr (Equiv.refl _)
    omega
  have hres : IsResidueFieldPBasis (ringExpChar K) (Desingularization.LogRegularModels.localizationAt A P) W' := by
    have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
    rw [ringExpChar.eq K p]
    refine ⟨fun i => (z (eqd.symm i)).2, fun f hf => ?_, fun cK hcK hsum β => ?_⟩
    · obtain ⟨a, ha⟩ := resgen ⟨f, hf⟩
      refine ⟨fun β => (a (fun j => β (eqd j)) : K), fun β => (a _).2, ?_⟩
      have e1 : ∑ J, pMonomial p zS J * a J ^ p =
          ∑ β, pMonomial p (zS ∘ eqd.symm) β * a (fun j => β (eqd j)) ^ p := by
        rw [sum_pMonomial_comp_equiv]; simp
      rw [e1] at ha
      have := (coe_mem_nonUnits_iff _).2 ha
      simpa [pMonomial, zS, W'] using this
    · let aR : (Fin d' → Fin p) → Desingularization.LogRegularModels.localizationAt A P := fun β => ⟨cK β, hcK β⟩
      have hm : ∑ β, pMonomial p (zS ∘ eqd.symm) β * aR β ^ p ∈ maximalIdeal (Desingularization.LogRegularModels.localizationAt A P) := by
        rw [← coe_mem_nonUnits_iff]
        simpa [pMonomial, zS, W', aR] using hsum
      rw [sum_pMonomial_comp_equiv] at hm
      have h1 := resind _ hm (fun j => β (eqd j))
      simp only [Equiv.apply_symm_apply] at h1
      exact (coe_mem_nonUnits_iff (aR β)).2 h1
  have hmaxl : Desingularization.LogRegularModels.nonUnits (Desingularization.LogRegularModels.localizationAt A P) = Desingularization.LogRegularModels.spanIn (Desingularization.LogRegularModels.localizationAt A P)
      ({f | ∃ a ∈ Q.map φ, a ≠ 0 ∧ f = ((∏ i, e' i ^ a i : Kˣ) : K)} ∪ Set.range y') := by
    apply Set.Subset.antisymm
    · intro x hx
      have hx' := (coe_mem_nonUnits_iff ⟨x, hx.1⟩).1 hx
      have hx'' := hmax hx'
      rw [← Ideal.span_union] at hx''
      have := coe_mem_spanIn_of_mem_span _ hx''
      refine spanIn_subset_spanIn (fun s hs => ?_) this
      obtain ⟨t, ht, rfl⟩ := hs
      rcases ht with ⟨a, ha, hnu, hat⟩ | ⟨j, rfl⟩
      · refine ⟨laurentMonomial e a / laurentMonomial e' (φ a), (hunit' a).1, laurentMonomial e' (φ a),
          Or.inl ⟨φ a, AddSubmonoid.mem_map_of_mem _ ha, fun h0 => hnu ((hker' a ha).1 h0), rfl⟩, ?_⟩
        rw [hat, div_mul_cancel₀ _ (laurentMonomial_ne_zero _ _)]
      · refine ⟨1, Subalgebra.one_mem _, y' (eqc j), Or.inr ⟨eqc j, rfl⟩, ?_⟩
        simp [y', yR, zS]
    · refine spanIn_subset_nonUnits ?_
      rintro s (⟨a', ha', hne, rfl⟩ | ⟨j, rfl⟩)
      · obtain ⟨a, ha, rfl⟩ := AddSubmonoid.mem_map.1 ha'
        have hnu : laurentMonomial e a ∈ Desingularization.LogRegularModels.nonUnits (Desingularization.LogRegularModels.localizationAt A P) := ⟨hmonoR a ha, fun hu => hne ((hker' a ha).2 hu)⟩
        have := mul_mem_nonUnits_of_isUnitIn (isUnitIn_inv (hunit' a)) hnu
        have h1 := laurentMonomial_ne_zero e a
        have h2 := laurentMonomial_ne_zero e' (φ a)
        convert this using 1
        show laurentMonomial e' (φ a) = _
        field_simp
      · exact (coe_mem_nonUnits_iff _).2 (hbm _)
  have hbdry : ∃ a₀' ∈ Q.map φ, (∀ a ∈ Q.map φ, ∃ n : ℕ, n • a₀' - a ∈ Q.map φ) ∧
      Desingularization.LogRegularModels.radical (Desingularization.LogRegularModels.localizationAt A P) (π (Desingularization.LogRegularModels.localizationAt A P)) = Desingularization.LogRegularModels.radical (Desingularization.LogRegularModels.localizationAt A P) {((∏ i, e' i ^ a₀' i : Kˣ) : K)} := by
    refine ⟨φ a₀, AddSubmonoid.mem_map_of_mem _ ha₀, fun a' ha' => ?_, ?_⟩
    · obtain ⟨a, ha, rfl⟩ := AddSubmonoid.mem_map.1 ha'
      obtain ⟨n, hn⟩ := hord a ha
      exact ⟨n, by rw [← map_nsmul, ← map_sub]; exact AddSubmonoid.mem_map_of_mem _ hn⟩
    · rw [hrad _ ⟨P, hP, rfl⟩]
      have := radical_unit_mul (R := Desingularization.LogRegularModels.localizationAt A P) (x := laurentMonomial e' (φ a₀)) (hunit' a₀)
      rw [div_mul_cancel₀ _ (laurentMonomial_ne_zero _ _)] at this
      exact this.symm ▸ rfl
  have htay : (∀ D : Derivation (Desingularization.LogResolution.primeSubfield k) K K, (∀ i, D (e i : K) = 0) → (∀ i, D (y i) = 0) →
        (∀ i, D (W i) = 0) → D = 0) →
      (∀ τ : K →ₐ[Desingularization.LogResolution.primeSubfield k] MvPowerSeries (Fin r ⊕ Fin c ⊕ Fin d) K, IsLogTaylorMap (k := k) e y W 1 τ →
        ∀ f ∈ A, CoeffsIn (A : Set K) (τ f)) →
      ∀ τ τ', IsLogTaylorMap (k := k) e y W 1 τ → IsLogTaylorMap (k := k) e' y' W' 1 τ' →
        ∃ cc : (Fin r' ⊕ Fin c' ⊕ Fin d') → MvPowerSeries (Fin r ⊕ Fin c ⊕ Fin d) K,
          Desingularization.LogResolution.BirationalAlgebra.LogCharts.IsReparametrization (Desingularization.LogRegularModels.localizationAt A P) cc ∧ ∀ f, τ f = subst cc (τ' f) := by
    intro hker hkeep τ τ' hτ hτ'
    have : P.IsPrime := hP
    have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
    let R0 := (Desingularization.LogRegularModels.localizationAt A P).restrictScalars (Desingularization.LogResolution.primeSubfield k)
    have hcf : ∀ J : S → Fin p, ∃ cf : S → K, (∀ s, cf s ∈ Desingularization.LogRegularModels.localizationAt A P) ∧
        ∀ D : Derivation (Desingularization.LogResolution.primeSubfield k) K K, D (∏ s : S, zK s ^ (J s : ℕ)) = ∑ s : S, cf s * D (zK s) := by
      intro J
      obtain ⟨cf, h1, h2⟩ := exists_derivation_prod_pow_eq_sum (k₀ := Desingularization.LogResolution.primeSubfield k) (Desingularization.LogRegularModels.localizationAt A P) Finset.univ (fun s : S => zK s)
        (fun s => hzK s) (fun s => (J s : ℕ))
      exact ⟨cf, h1, fun D => h2 D⟩
    choose cf hcfR hcfD using hcf
    let jk : Fin c' → Fin sg ⊕ Fin c ⊕ Fin d := fun k => (eqc.symm k).1
    let sk : Fin d' → Fin sg ⊕ Fin c ⊕ Fin d := fun k => (eqd.symm k).1
    let coefY : Fin c' → S → K := fun k s => ∑ J, cf J s * ((bb (jk k) J : Desingularization.LogRegularModels.localizationAt A P) : K) ^ p
    let Jz : Matrix (Fin c' ⊕ Fin d') (Fin sg ⊕ Fin c ⊕ Fin d) K := Matrix.of fun i t =>
      match i with
      | Sum.inl k => (if t = jk k then 1 else 0) - ∑ s : S, (if t = s.1 then coefY k s else 0)
      | Sum.inr k => if t = sk k then 1 else 0
    have hpw : ∀ (D : Derivation (Desingularization.LogResolution.primeSubfield k) K K) (x : K), D (x ^ p) = 0 := fun D x => by
      rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
    have hJy : ∀ D : Derivation (Desingularization.LogResolution.primeSubfield k) K K, ∀ j, D (y' j) = ∑ t, Jz (Sum.inl j) t * D (zK t) := by
      intro D j
      have e1 : y' j = zK (jk j) - ∑ J, (∏ s : S, zK s ^ (J s : ℕ)) * ((bb (jk j) J : Desingularization.LogRegularModels.localizationAt A P) : K) ^ p := by
        simp only [y', yR, zS, pMonomial]
        push_cast
        rfl
      have e2 : ∀ J, D ((∏ s : S, zK s ^ (J s : ℕ)) * ((bb (jk j) J : Desingularization.LogRegularModels.localizationAt A P) : K) ^ p) =
          ∑ s : S, (cf J s * ((bb (jk j) J : Desingularization.LogRegularModels.localizationAt A P) : K) ^ p) * D (zK s) := by
        intro J
        rw [Derivation.leibniz, hpw, smul_zero, zero_add, smul_eq_mul, hcfD, Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => by ring
      rw [e1, map_sub, map_sum]
      simp only [e2]
      have e3 : ∀ t, Jz (Sum.inl j) t * D (zK t) = (if t = jk j then D (zK t) else 0) -
          ∑ s : S, (if t = s.1 then coefY j s * D (zK t) else 0) := by
        intro t
        simp only [Jz, Matrix.of_apply, sub_mul, Finset.sum_mul, ite_mul, one_mul, zero_mul]
      simp only [e3, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      congr 1
      rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin sg ⊕ Fin c ⊕ Fin d)))]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
      simp only [coefY, Finset.sum_mul]
    have hJW : ∀ D : Derivation (Desingularization.LogResolution.primeSubfield k) K K, ∀ j, D (W' j) = ∑ t, Jz (Sum.inr j) t * D (zK t) := by
      intro D j
      simp only [Jz, Matrix.of_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rfl
    let hz : (Fin sg ⊕ Fin c ⊕ Fin d) ≃ (Fin c' ⊕ Fin d') :=
      (Equiv.sumCompl (fun t => t ∈ S)).symm.trans ((Equiv.sumComm _ _).trans (Equiv.sumCongr eqc eqd))
    have hzs1 : ∀ k, hz.symm (Sum.inl k) = jk k := fun k => rfl
    have hzs2 : ∀ k, hz.symm (Sum.inr k) = sk k := fun k => rfl
    have hjkS : ∀ k, jk k ∉ S := fun k => (eqc.symm k).2
    have hskS : ∀ k, sk k ∈ S := fun k => (eqd.symm k).2
    have hJs : Jz.submatrix id hz.symm =
        Matrix.fromBlocks 1 (Matrix.of fun k k' => -coefY k (eqd.symm k')) 0 1 := by
      ext (i | i) (l | l)
      · simp only [Matrix.submatrix_apply, id, Matrix.of_apply, Matrix.fromBlocks_apply₁₁, hzs1, Jz, Matrix.one_apply]
        have h0 : ∀ s : S, ¬ (jk l = s.1) := fun s h => hjkS l (h ▸ s.2)
        simp only [h0, if_false, Finset.sum_const_zero, sub_zero]
        by_cases h : i = l
        · subst h; simp
        · rw [if_neg, if_neg h]
          intro h'; apply h; exact (eqc.symm.injective (Subtype.ext h')).symm
      · simp only [Matrix.submatrix_apply, id, Matrix.of_apply, Matrix.fromBlocks_apply₁₂, hzs2, Jz, Matrix.of_apply]
        have h1 : ¬ (sk l = jk i) := fun h => hjkS i (h ▸ hskS l)
        rw [if_neg h1, zero_sub, Finset.sum_eq_single (eqd.symm l)]
        · simp [sk]
        · intro s _ hs; rw [if_neg]; intro h; exact hs (Subtype.ext h).symm
        · simp
      · simp only [Matrix.submatrix_apply, id, Matrix.of_apply, Matrix.fromBlocks_apply₂₁, hzs1, Jz, Matrix.zero_apply]
        rw [if_neg]; intro h; exact hjkS l (h ▸ hskS i)
      · simp only [Matrix.submatrix_apply, id, Matrix.of_apply, Matrix.fromBlocks_apply₂₂, hzs2, Jz, Matrix.one_apply]
        by_cases h : i = l
        · subst h; simp
        · rw [if_neg, if_neg h]
          intro h'; apply h; exact (eqd.symm.injective (Subtype.ext h')).symm
    have hJ : Desingularization.LogRegularModels.IsUnitIn R0 (Matrix.det (Jz.submatrix id hz.symm)) := by
      rw [hJs, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, one_mul]; exact isUnitIn_one _
    have hdet := isUnitIn_det_taylorReparametrization (k := Desingularization.LogResolution.primeSubfield k) hτ R0 b g Pinv eb hPinv (fun l => isUnitIn_restrictScalars _ (hgU l))
      y' W' Jz hJy hJW hz hJ
    have hR := coeffsIn_localizationAt_of_coeffsIn A P τ.toRingHom hτ.1 (hkeep τ hτ)
    refine ⟨taylorReparametrization τ e' y' W', ⟨fun i => ⟨?_, constantCoeff_taylorReparametrization _ _ _ _ hτ.1 i⟩, _, isUnitIn_of_restrictScalars _ hdet⟩, ?_⟩
    · rcases i with j | j | j
      · exact coeffsIn_mul_C_inv_sub_one R0 τ (prod_zpow_mem_unitsWithIntegralTaylorFactor hτ (b j))
      · exact coeffsIn_sub _ (hR _ (yR _).2) (coeffsIn_C _ (yR _).2)
      · exact coeffsIn_sub _ (hR _ (z _).2) (coeffsIn_C _ (z _).2)
    · exact taylorMap_eq_subst_taylorReparametrization e' y' W' τ τ' hτ.1 hτ'
        (fun D he' hy' hW' => derivation_eq_zero_of_det_ne_zero hker hτ e' y' W' _ hdet.2.1 D he' hy' hW')
  exact ⟨LogCoordinatesFFinite.mk r' c' d' e' (Q.map φ) y' W' hfg' hsat' hgen' hmaxl hres
    (by rw [hcard]; exact hdim) hbdry, φ, hsurj, rfl, hker', hunit', htay⟩

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.PIndependentReparametrization
