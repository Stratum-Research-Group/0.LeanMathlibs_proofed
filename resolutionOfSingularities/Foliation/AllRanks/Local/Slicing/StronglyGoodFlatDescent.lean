import Mathlib
import Foliation.AllRanks.Local.GoodLocus.StronglyGoodEtaleInvariance

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts GoodLocus

section Acts

variable {k : Type*} [Field k] {O : Type*} [CommRing O] [Algebra k O] [IsLocalRing O]

theorem maximalIdeal_sq_le_conormalIdeal (TT : Submodule O (Derivation k O O)) : maximalIdeal O ^ 2 ≤ conormalIdeal TT := by
  rw [sq]
  refine Ideal.mul_le.2 fun a ha b hb => ⟨Ideal.mul_mem_left _ _ hb, fun X hX => ?_⟩
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  exact add_mem (Ideal.mul_mem_right _ _ ha) (Ideal.mul_mem_right _ _ hb)

theorem isInvariantCotangentElt_apply_of_data {TT : Submodule O (Derivation k O O)} {s c : ℕ} {X : Fin s → Derivation k O O}
    {f : Fin c → O} {a : Fin s → Fin c → Fin c → O} (h : IsIsotropyConormalData TT X f a) {Y : Derivation k O O}
    (hY : IsSingularDerivationIn TT Y) {g : O} (hg : IsInvariantCotangentElt TT g) : IsInvariantCotangentElt TT (Y g) := by
  classical
  obtain ⟨hX, hf, ha⟩ := h
  show Y g ∈ conormalIdeal TT
  have hsq := maximalIdeal_sq_le_conormalIdeal TT
  have hfI : ∀ l, f l ∈ conormalIdeal TT := fun l => hf.1 l
  have hXf : ∀ j i, X j (f i) ∈ conormalIdeal TT := by
    intro j i
    have e : X j (f i) = (X j (f i) - ∑ l, a j i l * f l) + ∑ l, a j i l * f l := by ring
    rw [e]
    exact add_mem (hsq (ha j i)) (Ideal.sum_mem _ fun l _ => Ideal.mul_mem_left _ _ (hfI l))
  obtain ⟨cc, hcc⟩ := hf.2.1 g hg
  have hXg : ∀ j, X j g ∈ conormalIdeal TT := by
    intro j
    have e : g = (g - ∑ i, cc i * f i) + ∑ i, cc i * f i := by ring
    rw [e, map_add, map_sum]
    refine add_mem (hsq (derivation_apply_mem_sq_of_apply_mem_maximalIdeal (hX.1 j).2 hcc)) (Ideal.sum_mem _ fun i _ => ?_)
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    refine add_mem (Ideal.mul_mem_left _ _ (hXf j i)) (hsq ?_)
    rw [sq]; exact Ideal.mul_mem_mul (hf.1 i).1 ((hX.1 j).2 _)
  obtain ⟨b, hb⟩ := hX.2.1 Y hY
  have e : Y g = (Y - ∑ j, b j • X j) g + ∑ j, b j * X j g := by
    rw [Derivation.sub_apply, derivation_sum_smul_apply]; ring
  rw [e]
  exact add_mem (hsq (mem_maximalIdeal_smul_apply_isInvariantCotangentElt_mem_sq hb hg)) (Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hXg j))

end Acts

section Et

variable {k : Type*} [Field k] {O O' : Type*} [CommRing O] [CommRing O'] [Algebra k O] [Algebra k O']
  [Algebra O O'] [IsRegularLocalRing O] [IsRegularLocalRing O'] [IsLocalHom (algebraMap O O')]

theorem mem_maximalIdeal_of_algebraMap_mem {x : O} (hx : algebraMap O O' x ∈ maximalIdeal O') : x ∈ maximalIdeal O :=
  (mem_maximalIdeal _).2 fun hu => (mem_maximalIdeal _).1 hx (hu.map _)

variable {TT : Submodule O (Derivation k O O)} {ext : Derivation k O O → Derivation k O' O'}

theorem isInvariantCotangentElt_apply_of_data_extendedDerivations (hext : IsDerivationExtension TT ext) (hH : ExtensionMapsIntoMaximalIdeal TT ext) {s c : ℕ} {X : Fin s → Derivation k O' O'}
    {f : Fin c → O'} {a : Fin s → Fin c → Fin c → O'} (hd : IsIsotropyConormalData (extendedDerivations TT ext) X f a)
    {Y : Derivation k O O} (hY : IsSingularDerivationIn TT Y) {g : O} (hg : IsInvariantCotangentElt TT g) : IsInvariantCotangentElt TT (Y g) := by
  have h1 := isInvariantCotangentElt_apply_of_data hd (isSingularDerivationIn_extendedDerivations_of_extensionMapsIntoMaximalIdeal hH hY) (isInvariantCotangentElt_extendedDerivations_algebraMap hext hg)
  rw [hext.apply_algebraMap Y hY.1] at h1
  refine ⟨hY.2 g, fun W hW => mem_maximalIdeal_of_algebraMap_mem (O' := O') ?_⟩
  rw [← hext.apply_algebraMap W hW]
  exact h1.2 _ (ext_mem_extendedDerivations hW)

variable [Module.Flat O O']

theorem isInvariantCotangentBasis_map_of_maximalIdeal_map_eq (hm : (maximalIdeal O).map (algebraMap O O') = maximalIdeal O') (hext : IsDerivationExtension TT ext)
    {c : ℕ} {f : Fin c → O} (hf : IsInvariantCotangentBasis TT f) :
    IsInvariantCotangentBasis (extendedDerivations TT ext) (fun i => algebraMap O O' (f i)) := by
  have hF : IsRegularLocalRing (O' ⧸ (maximalIdeal O).map (algebraMap O O')) := by
    rw [hm]; exact (inferInstance : IsRegularLocalRing (ResidueField O'))
  refine ⟨fun i => isInvariantCotangentElt_extendedDerivations_algebraMap hext (hf.1 i), fun g hg => ?_, fun b hb => cotangent_map_injective_of_flat_regularFibre hF f (fun j => (hf.1 j).1) hf.2.2 b hb⟩
  have hgI : g ∈ (maximalIdeal O).map (algebraMap O O') := by rw [hm]; exact hg.1
  exact exists_conormal_coeffs_of_isInvariantCotangentElt_extendedDerivations hext hf hgI hg

theorem isIsotropyConormalData_map_of_maximalIdeal_map_eq (hm : (maximalIdeal O).map (algebraMap O O') = maximalIdeal O') (hext : IsDerivationExtension TT ext)
    (hH : ExtensionMapsIntoMaximalIdeal TT ext) {ρ : ℕ} (Z : Module.Basis (Fin ρ) O TT) {s c : ℕ} {X : Fin s → Derivation k O O}
    {f : Fin c → O} {a : Fin s → Fin c → Fin c → O} (hd : IsIsotropyConormalData TT X f a) :
    IsIsotropyConormalData (extendedDerivations TT ext) (fun j => ext (X j)) (fun i => algebraMap O O' (f i))
      (fun j i l => algebraMap O O' (a j i l)) := by
  obtain ⟨hX, hf, ha⟩ := hd
  refine ⟨isSingularDerivationBasis_extendedDerivations hext hH Z hX, isInvariantCotangentBasis_map_of_maximalIdeal_map_eq hm hext hf, fun j i => ?_⟩
  rw [hext.apply_algebraMap _ (hX.1 j).1]
  have := algebraMap_mem_maximalIdeal_sq_of_mem_sq (O' := O') (ha j i)
  simpa [map_sub, map_sum, map_mul] using this

theorem noNilpotentIsotropyMatrix_map_iff {s c : ℕ} (a : Fin s → Fin c → Fin c → O) :
    NoNilpotentIsotropyMatrix (fun j i l => algebraMap O O' (a j i l)) ↔ NoNilpotentIsotropyMatrix a := by
  classical
  let L := AlgebraicClosure (ResidueField O')
  letI : Algebra (ResidueField O) L :=
    ((algebraMap (ResidueField O') L).comp (algebraMap (ResidueField O) (ResidueField O'))).toAlgebra
  let Aκ : Fin s → Matrix (Fin c) (Fin c) (ResidueField O) := fun j => Matrix.of fun i l => residue O (a j i l)
  have hNB := exists_nonzero_nilpotent_combination_isAlgClosed_iff (ResidueField O) L s c Aκ
  have hmat : ∀ v : Fin s → L, (∑ j, v j • Matrix.of (fun i l : Fin c =>
      algebraMap (ResidueField O') L (residue O' (algebraMap O O' (a j i l))))) =
      ∑ j, v j • (Aκ j).map (algebraMap _ L) := by
    intro v
    ext i l
    simp [Matrix.sum_apply, Aκ, RingHom.algebraMap_toAlgebra, ResidueField.algebraMap_residue]
  constructor
  · intro h v hv hnil
    obtain ⟨w, hw, hwn⟩ := hNB.1 ⟨v, hv, hnil⟩
    exact h w hw (by rw [hmat]; exact hwn)
  · intro h v hv hnil
    rw [hmat] at hnil
    obtain ⟨w, hw, hwn⟩ := hNB.2 ⟨v, hv, hnil⟩
    exact h w hw hwn

theorem isStronglyGood_extendedDerivations_iff (hm : (maximalIdeal O).map (algebraMap O O') = maximalIdeal O')
    (TT : Submodule O (Derivation k O O)) [Module.Free O TT] [Module.Finite O TT]
    {ext : Derivation k O O → Derivation k O' O'} (hext : IsDerivationExtension TT ext) (hH : ExtensionMapsIntoMaximalIdeal TT ext) :
    IsStronglyGood (extendedDerivations TT ext) ↔ IsStronglyGood TT := by
  classical
  let Z := Module.finBasis O TT
  constructor
  · intro hSG'
    obtain ⟨s1, c1, X1, f1, a1, hd1, hNN1⟩ := (isStronglyGood_iff_exists_isotropyConormalData _).1 hSG'
    have hfin : TT.FG := Module.Finite.iff_fg.1 inferInstance
    obtain ⟨s, X, hX1, hX2, hX3⟩ := exists_basis_modulo_of_fg TT (isotropySubmodule TT) (maximalIdeal O • TT)
      (fun X hX => hX.1) le_rfl hfin
    have hmm : maximalIdeal O • (maximalIdeal O : Submodule O O) ≤ maximalIdeal O ^ 2 := by
      rw [Ideal.smul_eq_mul, sq]
    obtain ⟨c, f, hf1, hf2, hf3⟩ := exists_basis_modulo_of_fg (maximalIdeal O : Submodule O O) (conormalIdeal TT)
      (maximalIdeal O ^ 2) (fun f hf => hf.1) hmm (IsNoetherian.noetherian _)
    have hXb : IsSingularDerivationBasis TT X := ⟨fun j => hX1 j, fun Y hY => hX2 Y hY, hX3⟩
    have hfb : IsInvariantCotangentBasis TT f := ⟨fun i => hf1 i, fun g hg => by simpa [smul_eq_mul] using hf2 g hg,
      fun b hb => hf3 b (by simpa [smul_eq_mul] using hb)⟩
    have ha : ∀ j i, ∃ b : Fin c → O, X j (f i) - ∑ l, b l * f l ∈ maximalIdeal O ^ 2 := fun j i =>
      hfb.2.1 _ (isInvariantCotangentElt_apply_of_data_extendedDerivations hext hH hd1 (hXb.1 j) (hfb.1 i))
    choose a ha using ha
    have hd : IsIsotropyConormalData TT X f a := ⟨hXb, hfb, ha⟩
    have hd' := isIsotropyConormalData_map_of_maximalIdeal_map_eq hm hext hH Z hd
    exact isStronglyGood_of_noNilpotentIsotropyMatrix hd ((noNilpotentIsotropyMatrix_map_iff a).1 (noNilpotentIsotropyMatrix_independent_of_data _ hd1 hd' hNN1))
  · intro hSG
    obtain ⟨s, c, X, f, a, hd, hNN⟩ := (isStronglyGood_iff_exists_isotropyConormalData TT).1 hSG
    exact isStronglyGood_of_noNilpotentIsotropyMatrix (isIsotropyConormalData_map_of_maximalIdeal_map_eq hm hext hH Z hd) ((noNilpotentIsotropyMatrix_map_iff a).2 hNN)

end Et

end Foliation.AllRanks.Local.Slicing
