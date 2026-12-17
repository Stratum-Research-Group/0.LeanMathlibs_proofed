import Together.Embedded.Fitting.MinorsIdeal

open AlgebraicGeometry CategoryTheory TopologicalSpace Matrix TensorProduct

universe u

namespace Together.Embedded

open Desingularization

theorem minorsIdeal_sum_dite_lt {N : Type*} [AddCommMonoid N] {k c : ℕ} (hkc : k ≤ c)
    (G : Fin k → N) :
    ∑ j : Fin c, (if h : (j : ℕ) < k then G ⟨j, h⟩ else 0) = ∑ j : Fin k, G j := by
  let F : ℕ → N := fun n => if h : n < k then G ⟨n, h⟩ else 0
  have h1 : ∑ j : Fin c, (if h : (j : ℕ) < k then G ⟨j, h⟩ else 0) = ∑ j : Fin c, F j := rfl
  have h2 : ∑ j : Fin k, G j = ∑ j : Fin k, F j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [F, dif_pos j.2]
  rw [h1, h2, Fin.sum_univ_eq_sum_range F c, Fin.sum_univ_eq_sum_range F k,
    ← Finset.sum_range_add_sum_Ico F hkc]
  have h3 : ∑ n ∈ Finset.Ico k c, F n = 0 := by
    refine Finset.sum_eq_zero fun n hn => ?_
    have : ¬ n < k := by simp only [Finset.mem_Ico] at hn; omega
    simp only [F, dif_neg this]
  rw [h3, add_zero]

variable {M : Scheme.{u}} {X : Closeds M}

theorem hasMinorsProperty_minorsSheaf [IsNoetherian M] (D : FittingData M X) :
    HasMinorsProperty X (minorsSheaf D) := by
  classical
  intro x hxX B _ _ _ _ _ hkill μ' hμ' hΦB
  obtain ⟨α, hxU⟩ := D.cover x
  have hU : IsAffineOpen (D.U α).1 := (D.U α).2
  haveI := IsLocallyNoetherian.component_noetherian (D.U α)
  letI : Algebra Γ(M, (D.U α).1) (M.presheaf.stalk x) :=
    TopCat.Presheaf.algebra_section_stalk M.presheaf ⟨x, hxU⟩
  haveI hloc := hU.isLocalization_stalk ⟨x, hxU⟩
  let ψ : M.presheaf.stalk x →+* B := algebraMap (M.presheaf.stalk x) B
  let φ : Γ(M, (D.U α).1) →+* B := ψ.comp (algebraMap Γ(M, (D.U α).1) (M.presheaf.stalk x))
  have hIx : idealAt (Scheme.IdealSheafData.vanishingIdeal X) x =
      ((Scheme.IdealSheafData.vanishingIdeal X).ideal (D.U α)).map
        (algebraMap Γ(M, (D.U α).1) (M.presheaf.stalk x)) :=
    idealAt_eq_map_germ _ (D.U α) x hxU
  have hIx' : idealAt (Scheme.IdealSheafData.vanishingIdeal X) x =
      Ideal.span (Set.range (algebraMap Γ(M, (D.U α).1) (M.presheaf.stalk x) ∘ D.g α)) := by
    rw [hIx, D.span_g α, Ideal.map_span, Set.range_comp]
  have hI0 : ((Scheme.IdealSheafData.vanishingIdeal X).ideal (D.U α)).map φ = ⊥ := by
    rw [show φ = ψ.comp (algebraMap Γ(M, (D.U α).1) (M.presheaf.stalk x)) from rfl,
      ← Ideal.map_map, ← hIx, Ideal.map_eq_bot_iff_le_ker]
    intro a ha
    exact hkill a ha

  set F : D.ι → Ideal Γ(M, (D.U α).1) := fun β => (extIdeal (D.U β) (minorsLocal D β)).ideal (D.U α)
    with hFdef
  have hFα : F α = minorsLocal D α := ideal_extIdeal _ _
  have hΦBeq : Ideal.map ψ (idealAt (minorsSheaf D) x) = (∏ β, F β).map φ := by
    rw [idealAt_eq_map_germ _ (D.U α) x hxU, minorsSheaf, Scheme.IdealSheafData.ideal_sup,
      Pi.sup_apply, minorsIdeal_ideal_prod, Ideal.map_map]
    change Ideal.map φ _ = _
    rw [Ideal.map_sup, hI0, bot_sup_eq]
  have hsplit : (minorsLocal D α).map φ * (∏ β ∈ Finset.univ.erase α, F β).map φ =
      Ideal.span {μ'} := by
    rw [← hΦB, hΦBeq, ← Finset.mul_prod_erase Finset.univ F (Finset.mem_univ α), Ideal.map_mul, hFα]
  obtain ⟨ν, hν, hLoc⟩ := FactorLemma.factorLemma_left hμ' hsplit

  haveI hQ : (RingHom.ker ψ).IsPrime := RingHom.ker_isPrime ψ
  have hIxQ : idealAt (Scheme.IdealSheafData.vanishingIdeal X) x ≤ RingHom.ker ψ :=
    fun a ha => hkill a ha
  obtain ⟨P, hP, hPQ⟩ := Ideal.exists_minimalPrimes_le hIxQ
  have hq : P.under Γ(M, (D.U α).1) ∈ ((Scheme.IdealSheafData.vanishingIdeal X).ideal (D.U α)).minimalPrimes := by
    have hmap := IsLocalization.minimalPrimes_map (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl
      (M.presheaf.stalk x) ((Scheme.IdealSheafData.vanishingIdeal X).ideal (D.U α))
    rw [hIx] at hP
    rw [hmap] at hP
    exact hP
  set q := P.under Γ(M, (D.U α).1) with hqdef
  have hqφ : q.map φ = ⊥ := by
    rw [show φ = ψ.comp (algebraMap Γ(M, (D.U α).1) (M.presheaf.stalk x)) from rfl,
      ← Ideal.map_map, Ideal.map_eq_bot_iff_le_ker]
    exact le_trans (Ideal.map_comap_le) hPQ
  have hKzero : ∀ q' ∈ ((Scheme.IdealSheafData.vanishingIdeal X).ideal (D.U α)).minimalPrimes, q' ≠ q →
      (⨅ q'' ∈ ((Scheme.IdealSheafData.vanishingIdeal X).ideal (D.U α)).minimalPrimes \ {q'}, q'').map φ
        = ⊥ := by
    intro q' _ hne
    refine eq_bot_iff.mpr (le_trans (Ideal.map_mono ?_) hqφ.le)
    exact iInf₂_le q ⟨hq, by simpa using fun h => hne h.symm⟩
  set c := q.height.toNat with hcdef
  set K := ⨅ q'' ∈ ((Scheme.IdealSheafData.vanishingIdeal X).ideal (D.U α)).minimalPrimes \ {q}, q''
    with hKdef
  have hLocEq : (minorsLocal D α).map φ = (minorsIdeal (D.Λ α) (D.m α - c) * K).map φ := by
    apply le_antisymm
    · rw [minorsLocal, Ideal.map_sup, hI0, bot_sup_eq, Ideal.map_iSup]
      refine iSup_le fun q' => ?_
      rw [Ideal.map_iSup]
      refine iSup_le fun hq' => ?_
      by_cases hqq : q' = q
      · subst hqq; exact le_rfl
      · rw [Ideal.map_mul, hKzero q' hq' hqq, Ideal.mul_bot]; exact bot_le
    · refine Ideal.map_mono (le_trans ?_ le_sup_right)
      exact le_iSup₂_of_le (f := fun q (_ : q ∈ ((Scheme.IdealSheafData.vanishingIdeal X).ideal (D.U α)).minimalPrimes) =>
        minorsIdeal (D.Λ α) (D.m α - q.height.toNat) *
          ⨅ q' ∈ ((Scheme.IdealSheafData.vanishingIdeal X).ideal (D.U α)).minimalPrimes \ {q}, q') q hq le_rfl
  rw [hLocEq, Ideal.map_mul] at hLoc
  obtain ⟨ν₁, hν₁, hFmin⟩ := FactorLemma.factorLemma_left hν hLoc
  rw [minorsIdeal_map] at hFmin

  obtain ⟨ρ, hρ, κ, hFκ⟩ : ∃ ρ : Fin (D.m α - c) → Fin (D.m α), Function.Injective ρ ∧
      ∃ κ : Fin (D.m α - c) → Fin (D.r α),
        minorsIdeal ((D.Λ α).map φ) (D.m α - c) =
          Ideal.span {(((D.Λ α).map φ).submatrix ρ κ).det} := by
    by_cases hd : D.m α - c = 0
    · haveI : IsEmpty (Fin (D.m α - c)) := by rw [hd]; infer_instance
      refine ⟨Fin.castLE (Nat.sub_le _ _), Fin.castLE_injective _, fun i => isEmptyElim i, ?_⟩
      rw [det_isEmpty, Ideal.span_singleton_one, eq_top_iff, ← Ideal.span_singleton_one, Ideal.span_le,
        Set.singleton_subset_iff]
      have h1 := det_submatrix_mem_minorsIdeal ((D.Λ α).map φ) (Fin.castLE (Nat.sub_le (D.m α) c))
        (fun i => (isEmptyElim i : Fin (D.r α)))
      rwa [det_isEmpty] at h1
    · haveI : Nonempty (Fin (D.r α)) := by
        by_contra hne
        have hbot : minorsIdeal ((D.Λ α).map φ) (D.m α - c) = ⊥ := by
          rw [eq_bot_iff, minorsIdeal, Ideal.span_le]
          rintro _ ⟨r', c', rfl⟩
          exact absurd ⟨c' ⟨0, Nat.pos_of_ne_zero hd⟩⟩ hne
        rw [hbot] at hFmin
        exact hν₁ (Ideal.span_singleton_eq_bot.mp hFmin.symm)
      exact minorsIdeal_eq_span_det_of_isLocalRing _ (Nat.sub_le _ _) ν₁ hFmin

  have hmem : ∀ l, algebraMap Γ(M, (D.U α).1) (M.presheaf.stalk x) (D.g α l) ∈
      idealAt (Scheme.IdealSheafData.vanishingIdeal X) x := by
    intro l; rw [hIx']; exact Ideal.subset_span ⟨l, rfl⟩
  let gen : Fin (D.m α) → idealAt (Scheme.IdealSheafData.vanishingIdeal X) x := fun l => ⟨_, hmem l⟩
  let Y : Fin (D.m α) → B ⊗[M.presheaf.stalk x] idealAt (Scheme.IdealSheafData.vanishingIdeal X) x :=
    fun l => (1 : B) ⊗ₜ gen l
  have hsmul : ∀ (s : Γ(M, (D.U α).1)) (m : idealAt (Scheme.IdealSheafData.vanishingIdeal X) x),
      φ s • ((1 : B) ⊗ₜ[M.presheaf.stalk x] m) =
        (1 : B) ⊗ₜ (algebraMap Γ(M, (D.U α).1) (M.presheaf.stalk x) s • m) := by
    intro s m
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [show φ s = (algebraMap Γ(M, (D.U α).1) (M.presheaf.stalk x) s) • (1 : B) by
      rw [Algebra.smul_def, mul_one]; rfl, TensorProduct.smul_tmul]
  have hrel : ∀ col, ∑ l, ((D.Λ α).map φ) l col • Y l = 0 := by
    intro col
    have hsyz : (D.Λ α)ᵀ col ∈ syzygies (D.g α) := D.span_Λ α ▸ Submodule.subset_span ⟨col, rfl⟩
    rw [mem_syzygies] at hsyz
    simp only [transpose_apply] at hsyz
    have h0 : (∑ l, algebraMap Γ(M, (D.U α).1) (M.presheaf.stalk x) ((D.Λ α) l col) • gen l) = 0 := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul, smul_eq_mul, gen, Submodule.coe_zero]
      simp only [← map_mul, ← map_sum, hsyz, map_zero]
    calc ∑ l, ((D.Λ α).map φ) l col • Y l
        = ∑ l, (1 : B) ⊗ₜ[M.presheaf.stalk x]
            (algebraMap Γ(M, (D.U α).1) (M.presheaf.stalk x) ((D.Λ α) l col) • gen l) :=
          Finset.sum_congr rfl fun l _ => by rw [Matrix.map_apply]; exact hsmul _ _
      _ = (1 : B) ⊗ₜ[M.presheaf.stalk x]
            (∑ l, algebraMap Γ(M, (D.U α).1) (M.presheaf.stalk x) ((D.Λ α) l col) • gen l) := by
          rw [TensorProduct.tmul_sum]
      _ = 0 := by rw [h0, TensorProduct.tmul_zero]
  have hμle : minorsIdeal ((D.Λ α).map φ) (D.m α - c) ≤
      Ideal.span {(((D.Λ α).map φ).submatrix ρ κ).det} := hFκ.le
  have hcr := fun a => exists_relation_of_minorsIdeal_le ((D.Λ α).map φ) Y hrel ρ hρ κ hμle a
  choose bb hbb1 hbb0 hbbrel using hcr
  let μ : M.presheaf.stalk x :=
    algebraMap Γ(M, (D.U α).1) (M.presheaf.stalk x) (((D.Λ α).submatrix ρ κ).det)
  have hψμ : ψ μ = (((D.Λ α).map φ).submatrix ρ κ).det := by
    show φ _ = _
    rw [RingHom.map_det]
    rfl

  let s : Finset (Fin (D.m α)) := (Finset.univ.image ρ)ᶜ
  have hscard : s.card = D.m α - (D.m α - c) := by
    simp only [s, Finset.card_compl, Finset.card_image_of_injective _ hρ, Finset.card_univ,
      Fintype.card_fin]
  have hsc : s.card ≤ c := by rw [hscard]; omega
  let e := s.equivFin
  let yOut : Fin c → idealAt (Scheme.IdealSheafData.vanishingIdeal X) x :=
    fun j => if h : (j : ℕ) < s.card then gen (e.symm ⟨j, h⟩).1 else 0
  let gOut : Fin (D.m α - c) → idealAt (Scheme.IdealSheafData.vanishingIdeal X) x :=
    fun i => gen (ρ i)
  let bOut : Fin (D.m α - c) → Fin c → B :=
    fun i j => if h : (j : ℕ) < s.card then bb i (e.symm ⟨j, h⟩).1 else 0
  have hsumeq : ∀ i, (1 : B) ⊗ₜ[M.presheaf.stalk x] gOut i +
      ∑ j, bOut i j • ((1 : B) ⊗ₜ[M.presheaf.stalk x] yOut j) = ∑ l, bb i l • Y l := by
    intro i
    rw [← Finset.sum_add_sum_compl (Finset.univ.image ρ)]
    congr 1
    · rw [Finset.sum_image (fun a _ b _ h => hρ h), Finset.sum_eq_single i]
      · rw [hbb1, one_smul]
      · intro b _ hb; rw [hbb0 i b hb, zero_smul]
      · intro h; exact absurd (Finset.mem_univ i) h
    · have hterm : ∀ j : Fin c, bOut i j • ((1 : B) ⊗ₜ[M.presheaf.stalk x] yOut j) =
          if h : (j : ℕ) < s.card then bb i (e.symm ⟨j, h⟩).1 • Y (e.symm ⟨j, h⟩).1 else 0 := by
        intro j
        by_cases h : (j : ℕ) < s.card
        · simp only [bOut, yOut, dif_pos h]
          rfl
        · simp only [bOut, yOut, dif_neg h, zero_smul]
      rw [Finset.sum_congr rfl (fun j _ => hterm j),
        minorsIdeal_sum_dite_lt hsc (fun j => bb i (e.symm j).1 • Y (e.symm j).1)]
      rw [← Finset.sum_coe_sort s]
      exact Equiv.sum_comp e.symm (fun l : s => bb i l.1 • Y l.1)
  refine ⟨c, D.m α - c, yOut, gOut, P, hP, μ, bOut, ?_, ?_, ?_, ?_, ?_⟩
  · apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ (⟨j, rfl⟩ | ⟨i, rfl⟩)
      · exact (yOut j).2
      · exact (gOut i).2
    · refine (le_of_eq hIx').trans ?_
      rw [Ideal.span_le]
      rintro _ ⟨l, rfl⟩
      by_cases hl : l ∈ Finset.univ.image ρ
      · obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hl
        exact Ideal.subset_span (Or.inr ⟨a, rfl⟩)
      · have hls : l ∈ s := Finset.mem_compl.mpr hl
        have hj : ((e ⟨l, hls⟩ : Fin s.card) : ℕ) < s.card := (e ⟨l, hls⟩).2
        refine Ideal.subset_span (Or.inl ⟨⟨(e ⟨l, hls⟩ : ℕ), lt_of_lt_of_le hj hsc⟩, ?_⟩)
        simp only [yOut, dif_pos hj, Fin.eta, Equiv.symm_apply_apply]
        rfl
  · intro a ha
    exact (RingHom.mem_ker).mp (hPQ ha)
  · haveI := hP.1.1
    have hfin : q.height ≠ ⊤ := (Ideal.height_lt_top (hq.1.1.ne_top)).ne
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height P (Localization.AtPrime P),
      ← IsLocalization.height_under (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl P]
    rw [← hqdef, hcdef]
    have h1 : ((q.height.toNat : ℕ) : ℕ∞) = q.height := ENat.coe_toNat hfin
    rw [← h1]
    rfl
  · rw [hΦBeq, ← Finset.mul_prod_erase Finset.univ F (Finset.mem_univ α), Ideal.map_mul, hFα]
    refine le_trans (Ideal.mul_le_inf.trans inf_le_left) ?_
    rw [hLocEq, Ideal.map_mul]
    refine le_trans (Ideal.mul_le_inf.trans inf_le_left) ?_
    rw [minorsIdeal_map, hFκ, hψμ]
  · intro i
    rw [hsumeq i, hψμ]
    exact hbbrel i

theorem minorsIdealExists : MinorsIdealExists.{u} := by
  intro M E X Z hset
  obtain ⟨⟨hnoeth, -, -⟩, hreg, -, -, -, hgood⟩ := hset
  haveI := hnoeth
  obtain ⟨D⟩ := FittingData.nonempty (M := M) X
  exact ⟨minorsSheaf D, vanishingIdeal_le_minorsSheaf D, support_minorsSheaf_subset D E Z hreg hgood,
    hasMinorsProperty_minorsSheaf D⟩

end Together.Embedded
