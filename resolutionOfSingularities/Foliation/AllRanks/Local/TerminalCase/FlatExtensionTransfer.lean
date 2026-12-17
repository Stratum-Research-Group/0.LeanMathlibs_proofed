import Mathlib
import Foliation.AllRanks.Local.GoodLocus.StronglyGoodFlatBaseChange

namespace Foliation.AllRanks.Local.TerminalCase

open IsLocalRing Statement.RationalCharts GoodLocus

def CotangentInjective (O O' : Type*) [CommRing O] [CommRing O'] [Algebra O O'] [IsLocalRing O] [IsLocalRing O'] : Prop :=
  ∀ {n : ℕ} (f : Fin n → O), (∀ i, f i ∈ maximalIdeal O) →
    (∀ b : Fin n → O, ∑ i, b i * f i ∈ maximalIdeal O ^ 2 → ∀ i, b i ∈ maximalIdeal O) →
    ∀ c : Fin n → O', ∑ i, c i * algebraMap O O' (f i) ∈ maximalIdeal O' ^ 2 → ∀ i, c i ∈ maximalIdeal O'

variable {k : Type*} [Field k] {O O' : Type*} [CommRing O] [CommRing O'] [Algebra k O] [Algebra k O']
  [Algebra O O'] [IsLocalRing O] [IsLocalRing O'] [IsLocalHom (algebraMap O O')]

theorem linearIndependent_ext_basis [IsDomain O] (hreg0 : ∀ a : O, a ≠ 0 → IsSMulRegular O' (algebraMap O O' a))
    (TT : Submodule O (Derivation k O O))
    {ρ : ℕ} (Z : Module.Basis (Fin ρ) O TT) {ext : Derivation k O O → Derivation k O' O'} (hext : IsDerivationExtension TT ext) :
    LinearIndependent O' (fun i => ext (Z i : Derivation k O O)) := by
  classical
  let K := FractionRing O
  let v : O → (Fin ρ → K) := fun f t => algebraMap O K ((Z t : Derivation k O O) f)

  have hspan : Submodule.span K (Set.range v) = ⊤ := by
    by_contra hne
    obtain ⟨φ, hφ0, hφ⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 hne) inferInstance
    have hφv : ∀ f, φ (v f) = 0 := fun f => by
      have : φ (v f) ∈ (Submodule.span K (Set.range v)).map φ :=
        Submodule.mem_map_of_mem (Submodule.subset_span ⟨f, rfl⟩)
      rw [hφ] at this; exact this
    let lam : Fin ρ → K := fun t => φ (Pi.single t 1)
    have hφeq : ∀ w : Fin ρ → K, φ w = ∑ t, w t * lam t := by
      intro w
      conv_lhs => rw [← Finset.univ_sum_single w]
      rw [map_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [show Pi.single t (w t) = w t • (Pi.single t 1 : Fin ρ → K) by
        ext u; by_cases h : u = t <;> simp [h, Pi.single_apply]]
      rw [map_smul, smul_eq_mul]
    obtain ⟨dd, hdd⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors O)
      (Finset.univ.image lam)
    have hn : ∀ t, ∃ n : O, algebraMap O K n = (dd : O) • lam t := fun t =>
      hdd (lam t) (Finset.mem_image_of_mem _ (Finset.mem_univ t))
    choose n hn using hn
    have hsum0 : ∑ t, n t • (Z t : Derivation k O O) = 0 := by
      ext f
      rw [derivation_sum_smul_apply_algebra, Derivation.zero_apply]
      apply IsFractionRing.injective O K
      rw [map_sum, map_zero]
      have := hφv f
      rw [hφeq] at this
      calc ∑ t, algebraMap O K (n t * (Z t : Derivation k O O) f)
          = (dd : O) • ∑ t, v f t * lam t := by
            rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun t _ => ?_
            rw [map_mul, hn t, Algebra.smul_def, Algebra.smul_def]; simp only [v]; ring
        _ = 0 := by rw [this, smul_zero]
    have hsum0' : ∑ t, n t • Z t = 0 := by
      apply Subtype.ext; simpa [Submodule.coe_sum] using hsum0
    have hn0 := Fintype.linearIndependent_iff.1 Z.linearIndependent n hsum0'
    apply hφ0
    refine LinearMap.ext fun w => ?_
    rw [hφeq, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun t _ => ?_
    have h1 := hn t
    rw [hn0 t, map_zero, Algebra.smul_def] at h1
    have hd : algebraMap O K (dd : O) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors dd.2
    have : lam t = 0 := (mul_eq_zero.1 h1.symm).resolve_left hd
    rw [this, mul_zero]

  obtain ⟨g, hgS, hgspan, hgli⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range v)
  have hcard : Module.finrank K (Submodule.span K (Set.range v)) = ρ := by
    rw [hspan, finrank_top, Module.finrank_fin_fun]
  choose fu hfu using hgS
  let fρ : Fin ρ → O := fun u => fu (Fin.cast hcard.symm u)
  let AO : Matrix (Fin ρ) (Fin ρ) O := Matrix.of fun u t => (Z t : Derivation k O O) (fρ u)
  have hrows : LinearIndependent K (AO.map (algebraMap O K)).row := by
    have : (AO.map (algebraMap O K)).row = g ∘ Fin.cast hcard.symm := by
      funext u; funext t; rw [Function.comp_apply, ← hfu]; rfl
    rw [this]; exact hgli.comp _ (Fin.cast_injective _)
  have hdetK := Matrix.linearIndependent_rows_iff_isUnit.1 hrows
  have hdet0 : AO.det ≠ 0 := by
    intro h0
    have e : (AO.map (algebraMap O K)).det = algebraMap O K AO.det := (RingHom.map_det _ _).symm
    have : (AO.map (algebraMap O K)).det = 0 := by rw [e, h0, map_zero]
    rw [Matrix.isUnit_iff_isUnit_det, this] at hdetK
    exact not_isUnit_zero hdetK
  have hreg : IsSMulRegular O' (algebraMap O O' AO.det) := hreg0 _ hdet0

  rw [Fintype.linearIndependent_iff]
  intro a ha
  have hrow : ∀ u, ∑ t, algebraMap O O' (AO u t) * a t = 0 := by
    intro u
    have := congrArg (fun D : Derivation k O' O' => D (algebraMap O O' (fρ u))) ha
    simp only [derivation_sum_smul_apply_algebra, Derivation.zero_apply] at this
    rw [← this]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hext.apply_algebraMap _ (Z t).2, mul_comm]; rfl
  have hmv : (AO.map (algebraMap O O')).mulVec a = 0 := by
    funext u; simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]; exact hrow u
  have hadj := congrArg (fun w => (AO.map (algebraMap O O')).adjugate.mulVec w) hmv
  simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.mulVec_zero, Matrix.smul_mulVec,
    Matrix.one_mulVec] at hadj
  have e : (AO.map (algebraMap O O')).det = algebraMap O O' AO.det := (RingHom.map_det _ _).symm
  rw [e] at hadj
  intro t
  have h1 := congrFun hadj t
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
  exact hreg (by simpa [smul_eq_mul] using h1)

section
variable {TT : Submodule O (Derivation k O O)} {ext : Derivation k O O → Derivation k O' O'}

theorem isSingularDerivationBasis_ext (hext : IsDerivationExtension TT ext) (hH : ExtensionMapsIntoMaximalIdeal TT ext)
    {ρ : ℕ} (Z : Module.Basis (Fin ρ) O TT) (hli : LinearIndependent O' (fun t => ext (Z t : Derivation k O O)))
    {s : ℕ} {X : Fin s → Derivation k O O} (hX : IsSingularDerivationBasis TT X) :
    IsSingularDerivationBasis (extendedDerivations TT ext) (fun j => ext (X j)) := by
  classical
  refine ⟨fun j => isSingularDerivationIn_extendedDerivations_of_extensionMapsIntoMaximalIdeal hH (hX.1 j), fun Y hY => ?_, fun b hb => ?_⟩
  ·
    obtain ⟨α, rfl⟩ := exists_basis_combination_of_mem_extendedDerivations hext Z hY.1
    obtain ⟨p, C, Λ, hcC, hCind⟩ :=
      exists_decomposition_linearIndependent_over_extension (κ := ResidueField O) (κ' := ResidueField O') (fun t => residue O' (α t))
    choose l hl using fun (β : Fin p) (t : Fin ρ) => residue_surjective (R := O) (Λ β t)
    choose Ch hCh using fun β => residue_surjective (R := O') (C β)

    have hW : ∀ β, IsSingularDerivationIn TT (∑ t, l β t • (Z t : Derivation k O O)) := by
      intro β
      refine ⟨TT.sum_mem fun t _ => TT.smul_mem _ (Z t).2, fun f => ?_⟩
      have h0 : residue O' ((∑ t, α t • ext (Z t : Derivation k O O)) (algebraMap O O' f)) = 0 :=
        (residue_eq_zero_iff _).2 (hY.2 _)
      rw [derivation_sum_smul_apply_algebra] at h0
      have e : residue O' (∑ t, α t * ext (Z t : Derivation k O O) (algebraMap O O' f)) =
          ∑ β, algebraMap (ResidueField O) (ResidueField O')
            (∑ t, Λ β t * residue O ((Z t : Derivation k O O) f)) * C β := by
        simp only [map_sum, map_mul, hext.apply_algebraMap _ (Z _).2, ← ResidueField.algebraMap_residue, hcC,
          Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun t _ => by ring
      rw [e] at h0
      have hz := congrFun (hCind _ h0) β
      rw [← residue_eq_zero_iff, derivation_sum_smul_apply_algebra, map_sum]
      simp only [map_mul, hl]
      exact hz
    choose B hB using fun β => hX.2.1 _ (hW β)
    refine ⟨fun j => ∑ β, Ch β * algebraMap O O' (B β j), ?_⟩

    have hε : ∀ t, α t - ∑ β, algebraMap O O' (l β t) * Ch β ∈ maximalIdeal O' := by
      intro t
      rw [← residue_eq_zero_iff, map_sub, map_sum, hcC t, sub_eq_zero]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [map_mul, ← ResidueField.algebraMap_residue, hl, hCh]
    have hdiff : ∀ β, ∑ t, algebraMap O O' (l β t) • ext (Z t : Derivation k O O) -
        ∑ j, algebraMap O O' (B β j) • ext (X j) ∈ maximalIdeal O' • extendedDerivations TT ext := by
      intro β
      rw [← isDerivationExtension_map_sum_smul hext _ _ fun t => (Z t).2, ← isDerivationExtension_map_sum_smul hext _ _ fun j => (hX.1 j).1,
        ← isDerivationExtension_map_sub hext (hW β).1 (TT.sum_mem fun j _ => TT.smul_mem _ (hX.1 j).1)]
      exact isDerivationExtension_map_maximalIdeal_smul hext (hB β)
    have e : ∑ t, α t • ext (Z t : Derivation k O O) - ∑ j, (∑ β, Ch β * algebraMap O O' (B β j)) • ext (X j) =
        ∑ β, Ch β • (∑ t, algebraMap O O' (l β t) • ext (Z t : Derivation k O O) -
          ∑ j, algebraMap O O' (B β j) • ext (X j)) +
        ∑ t, (α t - ∑ β, algebraMap O O' (l β t) * Ch β) • ext (Z t : Derivation k O O) := by
      simp only [smul_sub, Finset.smul_sum, smul_smul, sub_smul, Finset.sum_smul, Finset.sum_sub_distrib]
      rw [Finset.sum_comm (f := fun β t => (Ch β * algebraMap O O' (l β t)) • ext (Z t : Derivation k O O)),
        Finset.sum_comm (f := fun j β => (Ch β * algebraMap O O' (B β j)) • ext (X j))]
      simp only [mul_comm (Ch _) (algebraMap O O' (l _ _))]
      abel
    rw [e]
    refine add_mem (Submodule.sum_mem _ fun β _ => Submodule.smul_mem _ _ (hdiff β))
      (Submodule.sum_mem _ fun t _ => Submodule.smul_mem_smul (hε t) (ext_mem_extendedDerivations (Z t).2))
  ·
    intro j
    obtain ⟨ε, hεm, hεe⟩ := exists_maximalIdeal_combination_of_mem_smul_extendedDerivations hext Z hb

    obtain ⟨μ, hXr⟩ := exists_basis_coords_of_mem Z X fun j => (hX.1 j).1
    have hextX : ∀ j, ext (X j) = ∑ t, algebraMap O O' (μ j t) • ext (Z t : Derivation k O O) := by
      intro j
      rw [show ext (X j) = ext (∑ t, μ j t • (Z t : Derivation k O O)) from congrArg ext (hXr j)]
      exact isDerivationExtension_map_sum_smul hext _ _ fun t => (Z t).2
    have hzero : ∑ t, ((∑ j, b j * algebraMap O O' (μ j t)) - ε t) • ext (Z t : Derivation k O O) = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, Finset.sum_smul, hεe]
      rw [sub_eq_zero]
      simp only [hextX, Finset.smul_sum, smul_smul]
      exact Finset.sum_comm
    have hcoef := Fintype.linearIndependent_iff.1 hli _ hzero
    have hcm : ∀ t, ∑ j, b j * algebraMap O O' (μ j t) ∈ maximalIdeal O' := by
      intro t; have := hcoef t; rw [sub_eq_zero] at this; rw [this]; exact hεm t
    obtain ⟨p, C, Λ, hcC, hCind⟩ :=
      exists_decomposition_linearIndependent_over_extension (κ := ResidueField O) (κ' := ResidueField O') (fun j => residue O' (b j))
    have hΛμ : ∀ β t, ∑ j, Λ β j * residue O (μ j t) = 0 := by
      intro β t
      have h0 : residue O' (∑ j, b j * algebraMap O O' (μ j t)) = 0 := (residue_eq_zero_iff _).2 (hcm t)
      have e : residue O' (∑ j, b j * algebraMap O O' (μ j t)) =
          ∑ β, algebraMap (ResidueField O) (ResidueField O') (∑ j, Λ β j * residue O (μ j t)) * C β := by
        simp only [map_sum, map_mul, ← ResidueField.algebraMap_residue, hcC, Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun j _ => by ring
      rw [e] at h0
      exact congrFun (hCind _ h0) β
    have hΛ : ∀ β j, Λ β j = 0 := by
      intro β
      choose l hl using fun j => residue_surjective (R := O) (Λ β j)
      have hmem : ∑ j, l j • X j ∈ maximalIdeal O • TT := by
        have e : ∑ j, l j • X j = ∑ t, (∑ j, l j * μ j t) • (Z t : Derivation k O O) := by
          conv_lhs => rw [show (fun j => l j • X j) = fun j => l j • ∑ t, μ j t • (Z t : Derivation k O O) from
            funext fun j => by rw [← hXr j]]
          simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
          exact Finset.sum_comm
        rw [e]
        refine Submodule.sum_mem _ fun t _ => Submodule.smul_mem_smul ?_ (Z t).2
        rw [← residue_eq_zero_iff, map_sum]
        simp only [map_mul, hl]
        exact hΛμ β t
      intro j
      rw [← hl j]
      exact (residue_eq_zero_iff _).2 (hX.2.2 l hmem j)
    rw [← residue_eq_zero_iff, hcC j]
    simp [hΛ]

theorem exists_isInvariantCotangentBasis_ext_extension [IsNoetherianRing O'] (hcot : CotangentInjective O O') (hext : IsDerivationExtension TT ext)
    {c : ℕ} {f : Fin c → O} (hf : IsInvariantCotangentBasis TT f) :
    ∃ (e : ℕ) (g : Fin e → O'), IsInvariantCotangentBasis (extendedDerivations TT ext) (conormalBasisAppend f g) := by
  classical
  let Q : Submodule O' O' := maximalIdeal O' ^ 2 ⊔ Ideal.span (Set.range fun j => algebraMap O O' (f j))
  have hmQ : maximalIdeal O' • (maximalIdeal O' : Submodule O' O') ≤ Q := by
    rw [Ideal.smul_eq_mul, ← sq]; exact le_sup_left
  obtain ⟨e, g, hg1, hg2, hg3⟩ := exists_basis_modulo_of_fg (maximalIdeal O' : Submodule O' O') (conormalIdeal (extendedDerivations TT ext)) Q
    (fun _ h => h.1) hmQ (IsNoetherian.noetherian _)
  have hmemQ : ∀ z, z ∈ Q → ∃ w ∈ maximalIdeal O' ^ 2, ∃ cc : Fin c → O',
      z = w + ∑ j, cc j * algebraMap O O' (f j) := by
    intro z hz
    obtain ⟨w, hw, y, hy, rfl⟩ := Submodule.mem_sup.1 hz
    obtain ⟨cc, rfl⟩ := (Ideal.mem_span_range_iff_exists_fun).1 hy
    exact ⟨w, hw, cc, rfl⟩
  refine ⟨e, g, fun i => ?_, fun y hy => ?_, fun d hd i => ?_⟩
  · rcases h : finSumFinEquiv.symm i with j | t
    · simp only [conormalBasisAppend, h, Sum.elim_inl]; exact isInvariantCotangentElt_extendedDerivations_algebraMap hext (hf.1 j)
    · simp only [conormalBasisAppend, h, Sum.elim_inr]; exact hg1 t
  · obtain ⟨b, hb⟩ := hg2 y hy
    obtain ⟨w, hw, cc, hcc⟩ := hmemQ _ hb
    refine ⟨fun i => Sum.elim cc b (finSumFinEquiv.symm i), ?_⟩
    have e1 : ∑ i, Sum.elim cc b (finSumFinEquiv.symm i) * conormalBasisAppend f g i =
        ∑ j, cc j * algebraMap O O' (f j) + ∑ t, b t * g t := by
      simp only [conormalBasisAppend]
      rw [sum_finSumFinEquiv_symm (fun x => Sum.elim cc b x * Sum.elim (fun j => algebraMap O O' (f j)) g x)]
      simp
    rw [e1]
    have : y - (∑ j, cc j * algebraMap O O' (f j) + ∑ t, b t * g t) = w := by
      rw [← sub_sub, sub_right_comm]
      simp only [smul_eq_mul] at hcc
      rw [hcc]; ring
    rw [this]; exact hw
  ·
    have e1 : ∑ i, d i * conormalBasisAppend f g i = ∑ j, d (finSumFinEquiv (Sum.inl j)) * algebraMap O O' (f j) +
        ∑ t, d (finSumFinEquiv (Sum.inr t)) * g t := by
      have := sum_finSumFinEquiv_symm (fun x => d (finSumFinEquiv x) * Sum.elim (fun j => algebraMap O O' (f j)) g x)
      simp only [Equiv.apply_symm_apply, Sum.elim_inl, Sum.elim_inr] at this
      rw [← this]; rfl
    rw [e1] at hd
    have hgQ : ∑ t, d (finSumFinEquiv (Sum.inr t)) • g t ∈ Q := by
      have : ∑ t, d (finSumFinEquiv (Sum.inr t)) • g t =
          (∑ j, d (finSumFinEquiv (Sum.inl j)) * algebraMap O O' (f j) +
            ∑ t, d (finSumFinEquiv (Sum.inr t)) * g t) -
          ∑ j, d (finSumFinEquiv (Sum.inl j)) * algebraMap O O' (f j) := by
        simp [smul_eq_mul]
      rw [this]
      exact sub_mem (le_sup_left (a := maximalIdeal O' ^ 2) hd)
        (le_sup_right (a := maximalIdeal O' ^ 2) (Ideal.sum_mem _ fun j _ =>
          Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)))
    have hdb := hg3 _ hgQ
    have hsq : ∑ t, d (finSumFinEquiv (Sum.inr t)) * g t ∈ maximalIdeal O' ^ 2 := by
      rw [sq]; exact Ideal.sum_mem _ fun t _ => Ideal.mul_mem_mul (hdb t) (hg1 t).1
    have hdc := hcot f (fun j => (hf.1 j).1) hf.2.2 _ (by
      have := sub_mem hd hsq; rwa [add_sub_cancel_right] at this)
    rcases h : finSumFinEquiv.symm i with j | t
    · have : i = finSumFinEquiv (Sum.inl j) := by rw [← h, Equiv.apply_symm_apply]
      rw [this]; exact hdc j
    · have : i = finSumFinEquiv (Sum.inr t) := by rw [← h, Equiv.apply_symm_apply]
      rw [this]; exact hdb t

end

theorem extendedDerivations_bracket_mem {TT : Submodule O (Derivation k O O)} {ext : Derivation k O O → Derivation k O' O'}
    (hext : IsDerivationExtension TT ext) (hinv : ∀ X ∈ TT, ∀ Y ∈ TT, ⁅X, Y⁆ ∈ TT) :
    ∀ X ∈ extendedDerivations TT ext, ∀ Y ∈ extendedDerivations TT ext, ⁅X, Y⁆ ∈ extendedDerivations TT ext := by
  refine span_lie_closed_of_lie_mem_span _ fun X hX Y hY => ?_
  obtain ⟨X0, hX0, rfl⟩ := hX
  obtain ⟨Y0, hY0, rfl⟩ := hY
  rw [← hext.map_lie X0 hX0 Y0 hY0]
  exact Submodule.subset_span ⟨_, hinv X0 hX0 Y0 hY0, rfl⟩

theorem extendedDerivations_free_involutive_isStronglyGood [IsRegularLocalRing O] [IsNoetherianRing O']
    (hreg0 : ∀ a : O, a ≠ 0 → IsSMulRegular O' (algebraMap O O' a)) (hcot : CotangentInjective O O')
    (TT : Submodule O (Derivation k O O)) [Module.Free O TT] [Module.Finite O TT]
    (hinv : ∀ X ∈ TT, ∀ Y ∈ TT, ⁅X, Y⁆ ∈ TT)
    {ext : Derivation k O O → Derivation k O' O'} (hext : IsDerivationExtension TT ext) (hH : ExtensionMapsIntoMaximalIdeal TT ext) :
    IsStronglyGood (extendedDerivations TT ext) ↔ IsStronglyGood TT := by
  classical
  let Z := Module.finBasis O TT
  have hfg : TT.FG := Module.Finite.iff_fg.1 inferInstance
  have hfg' : (extendedDerivations TT ext).FG := by
    rw [← extendedDerivations_eq_span hext Z]; exact Submodule.fg_span (Set.finite_range _)
  have hinv' := extendedDerivations_bracket_mem hext hinv
  obtain ⟨s, c, X, f, a, hX, hf, ha⟩ := exists_isotropyConormalData TT hfg hinv
  obtain ⟨e, g, hg⟩ := exists_isInvariantCotangentBasis_ext_extension hcot hext hf
  have hgt : ∀ t, conormalBasisAppend f g (finSumFinEquiv (Sum.inr t)) = g t := fun t => by simp [conormalBasisAppend]
  have hγ : ∀ j t, ∃ γ : Fin c → O', ext (X j) (g t) - ∑ l, γ l * algebraMap O O' (f l) ∈ maximalIdeal O' ^ 2 :=
    fun j t => exists_conormal_coeffs_of_isInvariantCotangentElt_extendedDerivations hext hf (hH _ (hX.1 j).1 (hX.1 j).2 _)
      (isInvariantCotangentElt_apply_of_isSingularDerivationIn_involutive hinv' (isSingularDerivationIn_extendedDerivations_of_extensionMapsIntoMaximalIdeal hH (hX.1 j)) (hgt t ▸ hg.1 (finSumFinEquiv (Sum.inr t))))
  choose γ hγ using hγ
  let a' : Fin s → Fin (c + e) → Fin (c + e) → O' := fun j => extendByZeroBlockMatrix (fun i0 l0 => algebraMap O O' (a j i0 l0)) (γ j)
  have ha' : ∀ j i, ext (X j) (conormalBasisAppend f g i) - ∑ l, a' j i l * conormalBasisAppend f g l ∈ maximalIdeal O' ^ 2 := by
    intro j i
    simp only [a', conormalBasisAppend]
    rw [sum_extendByZeroBlockMatrix_mul]
    rcases h : finSumFinEquiv.symm i with i0 | t
    · simp only [Sum.elim_inl, hext.apply_algebraMap _ (hX.1 j).1, ← map_mul, ← map_sum, ← map_sub]
      exact algebraMap_mem_maximalIdeal_sq_of_mem_sq (ha j i0)
    · simp only [Sum.elim_inr]; exact hγ j t
  have hd : IsIsotropyConormalData TT X f a := ⟨hX, hf, ha⟩
  have hd' : IsIsotropyConormalData (extendedDerivations TT ext) (fun j => ext (X j)) (conormalBasisAppend f g) a' := ⟨isSingularDerivationBasis_ext hext hH Z (linearIndependent_ext_basis hreg0 TT Z hext) hX, hg, ha'⟩
  suffices hNN : NoNilpotentIsotropyMatrix a' ↔ NoNilpotentIsotropyMatrix a by
    rw [isStronglyGood_iff_forall_isotropyConormalData _ hfg' hinv', isStronglyGood_iff_forall_isotropyConormalData _ hfg hinv]
    constructor
    · intro h s1 c1 X1 f1 a1 hd1; exact noNilpotentIsotropyMatrix_independent_of_data TT hd hd1 (hNN.1 (h _ _ _ _ _ hd'))
    · intro h s1 c1 X1 f1 a1 hd1; exact noNilpotentIsotropyMatrix_independent_of_data _ hd' hd1 (hNN.2 (h _ _ _ _ _ hd))

  let L := AlgebraicClosure (ResidueField O')
  letI : Algebra (ResidueField O) L :=
    ((algebraMap (ResidueField O') L).comp (algebraMap (ResidueField O) (ResidueField O'))).toAlgebra
  let Aκ : Fin s → Matrix (Fin c) (Fin c) (ResidueField O) := fun j => Matrix.of fun i l => residue O (a j i l)
  have hNB := exists_nonzero_nilpotent_combination_isAlgClosed_iff (ResidueField O) L s c Aκ
  have hblock : ∀ v : Fin s → L, (∑ j, v j • Matrix.of (fun i l : Fin (c + e) =>
      algebraMap (ResidueField O') L (residue O' (a' j i l)))) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (∑ j, v j • (Aκ j).map (algebraMap _ L))
        (0 : Matrix (Fin c) (Fin e) L)
        (∑ j, v j • Matrix.of (fun t l0 => algebraMap (ResidueField O') L (residue O' (γ j t l0))))
        (0 : Matrix (Fin e) (Fin e) L)) := by
    intro v
    ext i l
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul, a', extendByZeroBlockMatrix]
    rcases finSumFinEquiv.symm i with i0 | t <;> rcases finSumFinEquiv.symm l with l0 | t' <;>
      simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.sum_apply, Aκ, RingHom.algebraMap_toAlgebra,
        ResidueField.algebraMap_residue]
  have hNN' : NoNilpotentIsotropyMatrix a' ↔ ∀ v : Fin s → L, v ≠ 0 → ¬ IsNilpotent (∑ j, v j • (Aκ j).map (algebraMap _ L)) := by
    refine forall_congr' fun v => imp_congr_right fun _ => not_congr ?_
    change IsNilpotent (∑ j, v j • Matrix.of (fun i l : Fin (c + e) =>
      algebraMap (ResidueField O') L (residue O' (a' j i l)))) ↔ _
    rw [hblock, matrix_isNilpotent_reindex_iff, isNilpotent_fromBlocks_zero_right_iff]
  have hNNa : NoNilpotentIsotropyMatrix a ↔ ∀ v : Fin s → AlgebraicClosure (ResidueField O), v ≠ 0 →
      ¬ IsNilpotent (∑ j, v j • (Aκ j).map (algebraMap _ (AlgebraicClosure (ResidueField O)))) := Iff.rfl
  rw [hNN', hNNa]
  constructor
  · intro h v hv hnil; exact h _ (hNB.1 ⟨v, hv, hnil⟩).choose_spec.1 (hNB.1 ⟨v, hv, hnil⟩).choose_spec.2
  · intro h v hv hnil; exact h _ (hNB.2 ⟨v, hv, hnil⟩).choose_spec.1 (hNB.2 ⟨v, hv, hnil⟩).choose_spec.2

section RS

variable (k : Type*) {K O' : Type*} [Field k] [Field K] [Algebra k K] [CommRing O'] [Algebra K O'] [Algebra k O']
  [IsScalarTower k K O']

def restrictScalarsDerivation : Derivation K O' O' →ₗ[O'] Derivation k O' O' where
  toFun D := D.restrictScalars k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restrictScalarsDerivation_apply (D : Derivation K O' O') (f : O') : restrictScalarsDerivation k D f = D f := rfl

theorem restrictScalarsDerivation_injective : Function.Injective (restrictScalarsDerivation k (K := K) (O' := O')) := fun D E h =>
  Derivation.ext fun f => by
    have := congrArg (fun F : Derivation k O' O' => F f) h
    exact this

theorem isStronglyGood_of_map_restrictScalarsDerivation [IsLocalRing O'] (TT : Submodule O' (Derivation K O' O')) (h : IsStronglyGood (TT.map (restrictScalarsDerivation k))) :
    IsStronglyGood TT := by
  classical
  obtain ⟨s, c, X, f, a, hX, hf, ha, hnn⟩ := h
  have hmem : ∀ j, ∃ X' ∈ TT, restrictScalarsDerivation k X' = X j := fun j => (hX.1 j).1
  choose X' hX'T hX'e using hmem
  have happ : ∀ j g, X' j g = X j g := fun j g => by rw [← hX'e j]; rfl
  have hsm : (maximalIdeal O' • TT).map (restrictScalarsDerivation k) = maximalIdeal O' • TT.map (restrictScalarsDerivation k) := Submodule.map_smul'' _ _ _
  have hcc : ∀ g, IsInvariantCotangentElt TT g ↔ IsInvariantCotangentElt (TT.map (restrictScalarsDerivation k)) g := by
    intro g
    constructor
    · rintro ⟨hg, hY⟩
      refine ⟨hg, ?_⟩
      rintro _ ⟨Y, hY', rfl⟩
      exact hY Y hY'
    · rintro ⟨hg, hY⟩
      exact ⟨hg, fun Y hY' => hY _ ⟨Y, hY', rfl⟩⟩
  refine ⟨s, c, X', f, a, ⟨fun j => ⟨hX'T j, fun g => by rw [happ]; exact (hX.1 j).2 g⟩, fun Y hY => ?_,
    fun b hb => ?_⟩, ⟨fun i => (hcc _).2 (hf.1 i), fun g hg => hf.2.1 g ((hcc g).1 hg), hf.2.2⟩,
    fun j i => by rw [happ]; exact ha j i, hnn⟩
  · obtain ⟨b, hb⟩ := hX.2.1 (restrictScalarsDerivation k Y) ⟨⟨Y, hY.1, rfl⟩, fun g => hY.2 g⟩
    refine ⟨b, ?_⟩
    have e : restrictScalarsDerivation k (Y - ∑ j, b j • X' j) = restrictScalarsDerivation k Y - ∑ j, b j • X j := by
      simp only [map_sub, map_sum, map_smul, hX'e]
    rw [← e, ← hsm] at hb
    obtain ⟨Z, hZ, hZe⟩ := hb
    rwa [← restrictScalarsDerivation_injective k hZe]
  · apply hX.2.2 b
    rw [← hsm]
    refine ⟨_, hb, ?_⟩
    simp only [map_sum, map_smul, hX'e]

end RS

end Foliation.AllRanks.Local.TerminalCase
