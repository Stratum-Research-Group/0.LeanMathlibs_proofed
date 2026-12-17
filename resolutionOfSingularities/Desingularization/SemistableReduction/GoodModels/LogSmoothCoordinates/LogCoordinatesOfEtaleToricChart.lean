import Desingularization.SemistableReduction.GoodModels.LogSmoothCoordinates.LatticeMonomialIdealSpan
import Desingularization.SemistableReduction.GoodModels.LogSmoothCoordinates.ResidueBasisSeparatingPolynomial
import Desingularization.SemistableReduction.GoodModels.LogSmoothCoordinates.EtaleTranscendenceBound
import Desingularization.LogSmoothReduction.LogSmoothCharts.AlgebraicIndependentSubfamily
import Desingularization.LogSmoothReduction.LogSmoothCharts.CommonKernelLattice

open scoped NNReal

namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.ToricMonomials

universe u

theorem isAlgebraic_of_subfield_le {kk κ : Type*} [Field kk] [Field κ] [Algebra kk κ] (F : Subfield κ)
    (E : IntermediateField kk κ) (h : F ≤ E.toSubfield) {z : κ} (hz : IsAlgebraic F z) : IsAlgebraic E z := by
  obtain ⟨P, hP, hPz⟩ := hz
  let f : F →+* E := RingHom.codRestrict F.subtype E fun a => h a.2
  refine ⟨P.map f, (Polynomial.map_ne_zero_iff f.injective).2 hP, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  exact hPz

theorem radical_idealSpan {k Ks : Type u} [Field k] {vk : Valuation k ℝ≥0} [Field Ks] [Algebra k Ks]
    (R : Subalgebra vk.integer Ks) (X : Set Ks) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R X) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R X := by
  unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span
  rw [Submodule.span_eq]

theorem exists_logCoordinates_of_etale_toricChart (k : Type u) [Field k] (vk : Valuation k ℝ≥0) (O' : Type u) [CommRing O'] [IsDomain O']
    [IsDiscreteValuationRing O'] (κ' : O' ≃+* vk.integer) (h0 : CharZero (IsLocalRing.ResidueField O'))
    (Ks : Type u) [Field Ks] [Algebra k Ks] (A : Subalgebra vk.integer Ks) (n k' s : ℕ)
    (nr : Fin k' → (Fin n → ℤ) →+ ℤ) (q₀ : Fin n → ℤ) (hq : ∀ i, nr i q₀ = 1) (ϖ : O')
    (φ : Desingularization.SemistableModelConstruction.ToricModels.ToricModel O' (Desingularization.SemistableModelConstruction.ToricModels.monomialCone nr) ⟨q₀, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one hq⟩ s ϖ →+* A)
    (hA : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A) (_hsh : ∀ a, (∀ i, nr i a = 0) → a = 0) (hϖ : Irreducible ϖ) (het : φ.Etale)
    (hc : ∀ y : O', ((φ (algebraMap O' _ y) : A) : Ks) = algebraMap k Ks (κ' y : k))
    (ϖ₁ : O') (hϖ₁ : Irreducible ϖ₁) (S : Subalgebra vk.integer Ks) (hS : S ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A)
    (hnon : algebraMap k Ks (κ' ϖ₁ : k) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S) :
    ∃ C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates S (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S {algebraMap k Ks (κ' ϖ₁ : k)}), 0 < C.m := by
  classical
  obtain ⟨p, hp, rfl⟩ := hS
  haveI hloc : IsLocalRing (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) := Desingularization.SemistableReduction.LevelIdeals.RestrictedLocalization.isLocalRing_localizationAt hp

  obtain ⟨u₁, hu₁, hϖ₁u⟩ := Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.exists_unit_mul_eq_of_irreducible κ' hϖ hϖ₁
  have hu₁0 : u₁ ≠ 0 := by rintro rfl; rw [map_zero] at hu₁; exact zero_ne_one hu₁
  have hϖS : algebraMap k Ks (κ' ϖ : k) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) := by
    have e : algebraMap k Ks (κ' ϖ : k) = algebraMap k Ks u₁⁻¹ * algebraMap k Ks (κ' ϖ₁ : k) := by
      rw [hϖ₁u, ← map_mul, ← mul_assoc, inv_mul_cancel₀ hu₁0, one_mul]
    rw [e]
    exact mul_mem_nonUnits (Desingularization.SemistableReduction.LevelIdeals.RestrictedLocalization.mem_localizationAt_of_mem p
      (A.algebraMap_mem (⟨u₁⁻¹, Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.inv_mem_integer_of_val_eq_one hu₁⟩ : vk.integer))) hnon
  have hv : φ (chi hq ϖ s ⟨q₀, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one hq⟩) ∈ p := by
    refine mem_of_mem_nonUnits hp ?_
    have := coneMonomial_basePoint hq hc
    rw [mon] at this
    rw [this]; exact hϖS
  have hI := faceIndices_nonempty hp hv
  have hk : 0 < k' := by obtain ⟨i, -⟩ := hI; exact Fin.pos i
  obtain ⟨ℓ, r, l, b, hlL, hdec, huniq, hLspan⟩ := Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.exists_basis_adapted_to_ker_of_eq_one nr q₀ (faceIndices hq φ p) hI (fun i _ => hq i)
  set S := Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p with hSdef
  haveI hjO : IsLocalHom (jO κ' S) := by
    refine ⟨fun y hy => ?_⟩
    by_contra hyu
    have hym : y ∈ IsLocalRing.maximalIdeal O' := hyu
    rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ, Ideal.mem_span_singleton'] at hym
    obtain ⟨z, rfl⟩ := hym
    have hm : jO κ' S ϖ ∈ IsLocalRing.maximalIdeal S := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← isUnitIn_iff_isUnit]
      exact hϖS.2
    rw [map_mul] at hy
    exact (IsLocalRing.mem_maximalIdeal _).1 (Ideal.mul_mem_left _ _ hm) hy
  letI := residueFieldAlgebra κ' S
  haveI := h0
  set Θ := chartMap hq hc hϖ hp l hlL with hΘ
  set x : Fin ℓ ⊕ Fin s → IsLocalRing.ResidueField S :=
    fun i => IsLocalRing.residue S (chartGenerators hq hc hϖ hp l hlL i) with hx
  have hcompat : ∀ G, IsLocalRing.residue S (Θ G) =
      MvPolynomial.aeval x (MvPolynomial.map (IsLocalRing.residue O') G) :=
    fun G => residue_eval₂ κ' S (chartGenerators hq hc hϖ hp l hlL) G
  set E := IntermediateField.adjoin (IsLocalRing.ResidueField O') (Set.range x) with hE
  have hmemE : ∀ F, MvPolynomial.aeval x F ∈ E := fun F =>
    IntermediateField.algebra_adjoin_le_adjoin _ _ (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨F, rfl⟩)
  have hU := isUnitIn_prod_latticeMonomial hq hc hϖ hp l hlL
  have hx_alg : ∀ z : IsLocalRing.ResidueField S, IsAlgebraic E z := by
    intro z
    refine isAlgebraic_of_subfield_le _ _ ?_ ((maximalIdeal_span_residueField_isAlgebraic_of_etale hp φ het).2 z)
    rw [Subfield.closure_le]
    rintro _ ⟨t, rfl⟩
    show _ ∈ E
    obtain ⟨G, N, hGN⟩ := exists_chartMap_sub_mem_monomialIdeal hq hc hϖ hp l hlL hLspan t
    have hUt : (⟨∏ i, eps hq κ' φ (l i), hU.1⟩ : S) = Θ (∏ i, MvPolynomial.X (Sum.inl i)) :=
      Subtype.ext (chartMap_prod_X_inl hq hc hϖ hp l hlL).symm
    have hres : IsLocalRing.residue S ⟨((φ t : A) : Ks), le_localizationAt A p (φ t).2⟩ *
        IsLocalRing.residue S ⟨∏ i, eps hq κ' φ (l i), hU.1⟩ ^ N = IsLocalRing.residue S (Θ G) := by
      rw [← map_pow, ← map_mul, ← sub_eq_zero, ← RingHom.map_sub]
      exact (mem_nonUnits_iff_residue_eq_zero S _).1 (mem_nonUnits_of_mem_monomialIdeal hq hc hϖ hp _ hGN)
    have hUr : IsLocalRing.residue S ⟨∏ i, eps hq κ' φ (l i), hU.1⟩ ≠ 0 := (isUnitIn_iff_residue_ne_zero S _).1 hU
    have hUE : IsLocalRing.residue S ⟨∏ i, eps hq κ' φ (l i), hU.1⟩ ∈ E := by
      rw [hUt, hcompat]; exact hmemE _
    have hGE : IsLocalRing.residue S (Θ G) ∈ E := by rw [hcompat]; exact hmemE _
    have e : IsLocalRing.residue S ⟨((φ t : A) : Ks), le_localizationAt A p (φ t).2⟩ =
        IsLocalRing.residue S (Θ G) * (IsLocalRing.residue S ⟨∏ i, eps hq κ' φ (l i), hU.1⟩ ^ N)⁻¹ := by
      rw [← hres, mul_inv_cancel_right₀ (pow_ne_zero _ hUr)]
    change IsLocalRing.residue S ⟨((φ t : A) : Ks), le_localizationAt A p (φ t).2⟩ ∈ E
    rw [e]
    exact E.mul_mem hGE (E.inv_mem (pow_mem hUE N))

  obtain ⟨J, hJind, hJalg, g, hg0, hggen⟩ := Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.exists_algebraicIndependent_generic_generators_ker_aeval (kk := IsLocalRing.ResidueField O') x
  set c₀ := Fintype.card {i // i ∉ J} with hc₀
  set eC := Fintype.equivFin {i // i ∉ J}
  obtain ⟨Gt, hGt⟩ : ∃ Gt : Fin c₀ → MvPolynomial (Fin ℓ ⊕ Fin s) O',
      ∀ j, MvPolynomial.map (IsLocalRing.residue O') (Gt j) = g (eC.symm j) :=
    ⟨fun j => (MvPolynomial.map_surjective _ IsLocalRing.residue_surjective (g (eC.symm j))).choose,
      fun j => (MvPolynomial.map_surjective _ IsLocalRing.residue_surjective (g (eC.symm j))).choose_spec⟩
  have hy₀ : ∀ j, ((Θ (Gt j) : S) : Ks) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S := fun j => by
    rw [mem_nonUnits_iff_residue_eq_zero, hcompat, hGt]; exact hg0 _
  have hgen : ∀ F : MvPolynomial (Fin ℓ ⊕ Fin s) O', IsLocalRing.residue S (Θ F) = 0 →
      ∃ h : MvPolynomial (Fin ℓ ⊕ Fin s) O', IsLocalRing.residue S (Θ h) ≠ 0 ∧
        ∃ cf : Fin c₀ → MvPolynomial (Fin ℓ ⊕ Fin s) O',
          h * F - ∑ i, cf i * Gt i ∈ RingHom.ker (MvPolynomial.map (IsLocalRing.residue O')) := by
    intro F hF
    rw [hcompat] at hF
    obtain ⟨hb, hhb, hmem⟩ := hggen _ hF
    obtain ⟨h, rfl⟩ := MvPolynomial.map_surjective _ IsLocalRing.residue_surjective hb
    rw [Ideal.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨cb, hcb⟩ := hmem
    choose cl hcl using fun i => MvPolynomial.map_surjective (IsLocalRing.residue O') IsLocalRing.residue_surjective
      (cb i)
    refine ⟨h, by rw [hcompat]; exact hhb, fun j => cl (eC.symm j), ?_⟩
    rw [RingHom.mem_ker, map_sub, map_mul, map_sum, sub_eq_zero, ← hcb]
    simp only [map_mul, hcl, hGt]
    exact (Equiv.sum_comp eC.symm (fun i => cb i * g i)).symm

  set d := J.card with hd
  set eJ := J.equivFin
  obtain ⟨wS, hwS⟩ : ∃ wS : Fin d → S, ∀ i, wS i = chartGenerators hq hc hϖ hp l hlL (eJ.symm i) := ⟨_, fun _ => rfl⟩
  have hind : AlgebraicIndependent (IsLocalRing.ResidueField O') fun i => IsLocalRing.residue S (wS i) := by
    have hfun : (fun i => IsLocalRing.residue S (wS i)) = (fun j : (J : Set (Fin ℓ ⊕ Fin s)) => x j) ∘ eJ.symm := by
      funext i; rw [hwS]; rfl
    rw [hfun]
    exact hJind.comp eJ.symm eJ.symm.injective
  have halg' : ∀ z : IsLocalRing.ResidueField S, IsAlgebraic (IntermediateField.adjoin
      (IsLocalRing.ResidueField O') (Set.range fun i => IsLocalRing.residue S (wS i))) z := by
    intro z
    have hrange : (Set.range fun i => IsLocalRing.residue S (wS i)) = x '' ↑J := by
      ext w
      simp only [Set.mem_range, Set.mem_image, hwS]
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨eJ.symm i, (eJ.symm i).2, rfl⟩
      · rintro ⟨j, hj, rfl⟩; exact ⟨eJ ⟨j, hj⟩, by simp [hx]⟩
    rw [hrange]
    exact hJalg z (hx_alg z)
  obtain ⟨hres, hsep⟩ := isResidueBasis_and_exists_separating_polynomial κ' S wS hind halg'

  have hfin := trdeg_lt_alephZero_of_fg A hA.1 hA.2.1
  set D := (Algebra.trdeg k Ks).toNat with hDdef
  have hD : Algebra.trdeg k Ks = D := (Cardinal.cast_toNat_of_lt_aleph0 hfin).symm
  have hlow := card_le_trdeg hq hk hϖ het hc l b huniq
  rw [hD, Nat.cast_le] at hlow
  have hcard : c₀ + d = ℓ + s := by
    have h1 : c₀ = Fintype.card (Fin ℓ ⊕ Fin s) - J.card := by
      rw [hc₀, Fintype.card_subtype_compl, Fintype.card_coe]
    have h2 := Finset.card_le_univ J
    simp only [Fintype.card_sum, Fintype.card_fin] at h1 h2
    omega
  set c := D - r - d with hcdef
  have hc₀c : c₀ ≤ c := by omega
  obtain ⟨y, hy⟩ : ∃ y : Fin c → Ks, ∀ i : Fin c,
      y i = if h : (i : ℕ) < c₀ then ((Θ (Gt ⟨i, h⟩) : S) : Ks) else 0 := ⟨_, fun _ => rfl⟩
  have hY : ∀ j : Fin c₀, ((Θ (Gt j) : S) : Ks) ∈ Set.range y := fun j =>
    ⟨⟨j, lt_of_lt_of_le j.2 hc₀c⟩, by rw [hy]; simp [j.2]⟩
  refine ⟨⟨r, c, d, (faceIndices hq φ p).card, latticeMonomialUnit hq hc hϖ b, uniformizerPowerUnits nr (faceIndices hq φ p) b (ϖu κ' hϖ), y,
      fun i => (wS i : Ks), fun h => absurd h (Finset.card_pos.2 hI).ne',
      snd_eq_zero_of_mem_polytopeMonoid_of_inv_mem hϖ b l (faceIndices hq φ p) (fun i _ => hq i) huniq hLspan, ?_, hres, hsep, ?_,
      ⟨(κ' ϖ₁ : k), Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.map_uniformizer_ne_zero κ' hϖ₁, Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.valuation_map_uniformizer_lt_one κ' hϖ₁, radical_idealSpan _ _⟩⟩, Finset.card_pos.2 hI⟩
  · ext z
    constructor
    · intro hz
      exact mem_idealSpan_of_mem_nonUnits hq hc hϖ hp l hlL het hI hLspan b hdec Gt hgen (Set.range y) hY z hz
    · intro hz
      refine mem_nonUnits_of_mem_span hq hc hϖ hp ?_ z hz
      rintro _ (⟨q, hq1, h0', hn, rfl⟩ | ⟨i, rfl⟩)
      · exact monomialTerm_mem_nonunitsIn hq hc hϖ b hp q hq1 h0' hn
      · rw [hy]
        split_ifs with h
        · exact hy₀ _
        · exact ⟨Subalgebra.zero_mem _, fun h => h.2.1 rfl⟩
  · rw [hD]
    norm_cast
    omega

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.ToricMonomials
