import Mathlib
import Foliation.AllRanks.Local.GoodLocus.ExtendedFoliationFree
import Foliation.AllRanks.Local.GoodLocus.CotangentFlatInjective

namespace Foliation.AllRanks.Local.GoodLocus

open IsLocalRing Statement.RationalCharts

variable {k : Type*} [Field k] {O O' : Type*} [CommRing O] [CommRing O'] [Algebra k O] [Algebra k O']
  [Algebra O O'] [IsLocalRing O] [IsLocalRing O'] [IsLocalHom (algebraMap O O')]

theorem algebraMap_mem_maximalIdeal_sq_of_mem_sq {x : O} (hx : x ∈ maximalIdeal O ^ 2) : algebraMap O O' x ∈ maximalIdeal O' ^ 2 := by
  rw [sq] at hx ⊢
  refine Submodule.mul_induction_on hx (fun u hu v hv => ?_) (fun x y hx hy => ?_)
  · rw [map_mul]; exact Ideal.mul_mem_mul (map_nonunit _ _ hu) (map_nonunit _ _ hv)
  · rw [map_add]; exact add_mem hx hy

theorem map_maximalIdeal_le_maximalIdeal : (maximalIdeal O).map (algebraMap O O') ≤ maximalIdeal O' :=
  Ideal.map_le_iff_le_comap.2 fun x hx => map_nonunit _ _ hx

variable {TT : Submodule O (Derivation k O O)} {ext : Derivation k O O → Derivation k O' O'}

theorem ext_mem_extendedDerivations {X : Derivation k O O} (hX : X ∈ TT) : ext X ∈ extendedDerivations TT ext := Submodule.subset_span ⟨X, hX, rfl⟩

theorem isDerivationExtension_map_sub (hext : IsDerivationExtension TT ext) {A B : Derivation k O O} (hA : A ∈ TT) (hB : B ∈ TT) :
    ext (A - B) = ext A - ext B := by
  have := hext.map_add (A - B) (TT.sub_mem hA hB) B hB
  rw [sub_add_cancel] at this
  rw [this, add_sub_cancel_right]

theorem isDerivationExtension_map_maximalIdeal_smul (hext : IsDerivationExtension TT ext) {U : Derivation k O O} (hU : U ∈ maximalIdeal O • TT) :
    ext U ∈ maximalIdeal O' • extendedDerivations TT ext := by
  have key : ∀ U ∈ maximalIdeal O • TT, U ∈ TT ∧ ext U ∈ maximalIdeal O' • extendedDerivations TT ext := by
    intro U hU
    refine Submodule.smul_induction_on hU (fun r hr Z hZ => ?_) (fun x y hx hy => ?_)
    · refine ⟨TT.smul_mem r hZ, ?_⟩
      rw [hext.map_smul r Z hZ]
      exact Submodule.smul_mem_smul (map_nonunit _ _ hr) (ext_mem_extendedDerivations hZ)
    · refine ⟨TT.add_mem hx.1 hy.1, ?_⟩
      rw [hext.map_add x hx.1 y hy.1]; exact add_mem hx.2 hy.2
  exact (key U hU).2

theorem isInvariantCotangentElt_extendedDerivations_algebraMap (hext : IsDerivationExtension TT ext) {f : O} (hf : IsInvariantCotangentElt TT f) :
    IsInvariantCotangentElt (extendedDerivations TT ext) (algebraMap O O' f) := by
  refine ⟨map_nonunit _ _ hf.1, fun Y hY => ?_⟩
  induction hY using Submodule.span_induction with
  | mem Y hY =>
    obtain ⟨X, hX, rfl⟩ := hY
    rw [hext.apply_algebraMap X hX]; exact map_nonunit _ _ (hf.2 X hX)
  | zero => simp
  | add Y1 Y2 _ _ h1 h2 => rw [Derivation.add_apply]; exact add_mem h1 h2
  | smul a Y _ h => rw [Derivation.smul_apply, smul_eq_mul]; exact Ideal.mul_mem_left _ _ h

theorem isSingularDerivationIn_extendedDerivations_of_extensionMapsIntoMaximalIdeal (hH : ExtensionMapsIntoMaximalIdeal TT ext) {X : Derivation k O O} (hX : IsSingularDerivationIn TT X) :
    IsSingularDerivationIn (extendedDerivations TT ext) (ext X) :=
  ⟨ext_mem_extendedDerivations hX.1, fun g => map_maximalIdeal_le_maximalIdeal (hH X hX.1 hX.2 g)⟩

theorem derivation_eq_sum_basis_repr {ρ : ℕ} (Z : Module.Basis (Fin ρ) O TT) (X : Derivation k O O) (hX : X ∈ TT) :
    X = ∑ t, Z.repr ⟨X, hX⟩ t • (Z t : Derivation k O O) := by
  have h := congrArg Subtype.val (Z.sum_repr ⟨X, hX⟩)
  rw [Submodule.coe_sum] at h
  exact h.symm

theorem exists_basis_coords_of_mem {ρ : ℕ} (Z : Module.Basis (Fin ρ) O TT) {s : ℕ} (X : Fin s → Derivation k O O)
    (hX : ∀ j, X j ∈ TT) : ∃ μ : Fin s → Fin ρ → O, ∀ j, X j = ∑ t, μ j t • (Z t : Derivation k O O) :=
  ⟨fun j t => Z.repr ⟨X j, hX j⟩ t, fun j => derivation_eq_sum_basis_repr Z (X j) (hX j)⟩

theorem extendedDerivations_eq_span (hext : IsDerivationExtension TT ext) {ρ : ℕ} (Z : Module.Basis (Fin ρ) O TT) :
    Submodule.span O' (Set.range fun i => ext (Z i : Derivation k O O)) = extendedDerivations TT ext := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨i, rfl⟩; exact ext_mem_extendedDerivations (Z i).2
  · rintro _ ⟨X, hX, rfl⟩
    rw [show ext X = ext (∑ i, Z.repr ⟨X, hX⟩ i • (Z i : Derivation k O O)) from
      congrArg ext (derivation_eq_sum_basis_repr Z X hX), isDerivationExtension_map_sum_smul hext _ _ fun i => (Z i).2]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem exists_basis_combination_of_mem_extendedDerivations (hext : IsDerivationExtension TT ext) {ρ : ℕ} (Z : Module.Basis (Fin ρ) O TT) {Y : Derivation k O' O'}
    (hY : Y ∈ extendedDerivations TT ext) : ∃ α : Fin ρ → O', ∑ t, α t • ext (Z t : Derivation k O O) = Y := by
  rw [← extendedDerivations_eq_span hext Z] at hY
  exact (Submodule.mem_span_range_iff_exists_fun O').1 hY

theorem exists_maximalIdeal_combination_of_mem_smul_extendedDerivations (hext : IsDerivationExtension TT ext) {ρ : ℕ} (Z : Module.Basis (Fin ρ) O TT) {Y : Derivation k O' O'}
    (hY : Y ∈ maximalIdeal O' • extendedDerivations TT ext) :
    ∃ ε : Fin ρ → O', (∀ t, ε t ∈ maximalIdeal O') ∧ ∑ t, ε t • ext (Z t : Derivation k O O) = Y := by
  classical
  rw [← extendedDerivations_eq_span hext Z, Submodule.mem_ideal_smul_span_iff_exists_sum] at hY
  obtain ⟨a, ha, rfl⟩ := hY
  exact ⟨a, ha, by rw [Finsupp.sum_fintype]; simp⟩

theorem isSingularDerivationBasis_extendedDerivations [IsRegularLocalRing O] [Module.Flat O O'] (hext : IsDerivationExtension TT ext) (hH : ExtensionMapsIntoMaximalIdeal TT ext)
    {ρ : ℕ} (Z : Module.Basis (Fin ρ) O TT) {s : ℕ} {X : Fin s → Derivation k O O} (hX : IsSingularDerivationBasis TT X) :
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
    have hli : LinearIndependent O' (fun t => ext (Z t : Derivation k O O)) := isDerivationExtension_basis_linearIndependent TT Z hext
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

end Foliation.AllRanks.Local.GoodLocus
