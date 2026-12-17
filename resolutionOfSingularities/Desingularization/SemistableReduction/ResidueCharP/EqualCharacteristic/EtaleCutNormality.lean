import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.EtaleCutTranscendenceDegree
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.EtaleCut
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.AdjoinedChartEtale
noncomputable section
open scoped BigOperators NNReal TensorProduct
namespace Desingularization.SemistableReduction.LevelIdeals.LogChartDimension
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups IsLocalRing Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.SemistableOfSemistableStratum Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.CutOutProperties
universe u

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem isNoetherianRing_krullDim_trdeg_of_isLogChart (hB : SpecLocalizationProperties vk) {ξ R : Subalgebra vk.integer K} {ρ : ξ →ₐ[vk.integer] K'} (hξR : ξ ∈ spec R) (hρ : IsResidueMap ξ ρ)
    {π : IdealSheaf vk K} {A' : Subalgebra vk.integer K} {c c' d : ℕ} {y : Fin c' → K} {W : Fin d → K} (b : Fin c ↪ Fin c')
    (h : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsLogChart π A' (r := 0) (fun i => i.elim0) Set.univ y W (1, 0)) (hRA : R ∈ spec A')
    (hN : nonunitsIn ξ = span ξ (Set.range fun l => y (b l))) (hy : ∀ j, y j ∈ ξ) (hW : ∀ i, W i ∈ ξ) :
    IsNoetherianRing ξ ∧ ringKrullDim ξ = c ∧ Algebra.trdeg k K = ((0 + c : ℕ) : Cardinal.{u}) + Algebra.trdeg k K' ∧
      AlgebraicIndependent k (residuesOutsideCut ρ b hy hW) := by
  classical
  have hξl := (hB.spec_iff.1 hξR).1
  haveI : IsLocalRing ξ := hB.loc_iff.1 hξl
  have hξA := hB.trans hRA hξR
  have hAξ := (hB.spec_iff.1 hξA).2.1
  have hkξ : ∀ c, algebraMap k K c ∈ ξ := fun c => hAξ (algebraMap_mem_of_isLogChart h c)
  have hn := trdeg_eq_of_isLogChart h
  obtain ⟨hh, d0, hno, hdim, htr, hs⟩ := exists_ringKrullDim_add_trdeg_eq hB ξ (c' + d) h.1 hξA hn hkξ ρ hρ
  haveI := hno
  have hcut : ∀ l, y (b l) ∈ nonunitsIn ξ := fun l => by rw [hN]; exact Submodule.subset_span ⟨l, rfl⟩
  have hle := ringKrullDim_le_of_maximalIdeal_eq_span_range ξ _ (maximalIdeal_eq_span_of_nonunitsIn_eq_span hB ξ (fun l => y (b l)) (fun l => hy (b l)) hN)
  rw [hdim] at hle
  have hhc : hh ≤ c := by exact_mod_cast hle
  haveI halg := isAlgebraic_adjoin_residuesOutsideCut hB hρ b h hξA hcut hy hW
  set F := residuesOutsideCut ρ b hy hW with hF
  have hup := Algebra.IsAlgebraic.trdeg_le_cardinalMk k (Set.range F)
  rw [Cardinal.mk_fintype, htr] at hup
  have hd0 : d0 ≤ Fintype.card ({j : Fin c' // j ∉ Set.range b} ⊕ Fin d) :=
    (by exact_mod_cast hup : d0 ≤ Fintype.card (Set.range F)).trans (Fintype.card_range_le F)
  have hcc := card_compl_range_add b
  rw [Fintype.card_sum, Fintype.card_fin] at hd0
  have hhc' : hh = c := by omega
  have hd0' : d0 = Fintype.card {j : Fin c' // j ∉ Set.range b} + d := by omega
  refine ⟨hno, by rw [hdim, hhc'], ?_, ?_⟩
  · rw [hn, htr]; norm_cast; omega
  · refine (Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite k F ?_).1
    rw [Cardinal.mk_fintype, Cardinal.lift_natCast, htr, Cardinal.lift_natCast, Fintype.card_sum, Fintype.card_fin, hd0']

theorem residue_mem_adjoin_residuesOutsideCut (hB : SpecLocalizationProperties vk) {ξ : Subalgebra vk.integer K} {ρ : ξ →ₐ[vk.integer] K'} (hρ : IsResidueMap ξ ρ) {π : IdealSheaf vk K}
    {A' : Subalgebra vk.integer K} {c c' d : ℕ} {y : Fin c' → K} {W : Fin d → K} (b : Fin c ↪ Fin c')
    (h : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsLogChart π A' (r := 0) (fun i => i.elim0) Set.univ y W (1, 0)) (hξA : ξ ∈ spec A')
    (hcut : ∀ l, y (b l) ∈ nonunitsIn ξ) (hy : ∀ j, y j ∈ ξ) (hW : ∀ i, W i ∈ ξ)
    (hPA : monoidTermAlgebra (vk := vk) (r := 0) (fun i => i.elim0) (Set.univ : Set (k × (Fin 0 → ℤ))) y W ≤ A') :
    ∀ z (hz : z ∈ monoidTermAlgebra (vk := vk) (r := 0) (fun i => i.elim0) (Set.univ : Set (k × (Fin 0 → ℤ))) y W),
      ρ ⟨z, (hB.spec_iff.1 hξA).2.1 (hPA hz)⟩ ∈ Algebra.adjoin k (Set.range (residuesOutsideCut ρ b hy hW)) := by
  classical
  have hkA := algebraMap_mem_of_isLogChart h
  have hAξ := (hB.spec_iff.1 hξA).2.1
  have hkξ : ∀ c : k, algebraMap k K c ∈ ξ := fun c => hAξ (hkA c)
  set M := Algebra.adjoin k (Set.range (residuesOutsideCut ρ b hy hW))
  intro z hz
  induction hz using Algebra.adjoin_induction with
  | mem z hz =>
    rcases hz with (⟨q, -, rfl⟩ | ⟨j, rfl⟩) | ⟨i, rfl⟩
    · have e : monomialTerm (fun i : Fin 0 => i.elim0) q = algebraMap k K q.1 := by simp [monomialTerm]
      have : ρ ⟨monomialTerm (fun i : Fin 0 => i.elim0) q, hAξ (hPA (Algebra.subset_adjoin (Or.inl (Or.inl ⟨q, Set.mem_univ _, rfl⟩))))⟩ =
          algebraMap k K' q.1 := by
        rw [← Desingularization.SemistableReduction.LevelSubrings.FieldSubalgebra.residueMap_algebraMap hkξ ρ q.1]; congr 1; exact Subtype.ext e
      rw [this]; exact M.algebraMap_mem _
    · by_cases hj : j ∈ Set.range b
      · obtain ⟨l, rfl⟩ := hj
        have : ρ ⟨y (b l), hAξ (hPA (Algebra.subset_adjoin (Or.inl (Or.inr ⟨b l, rfl⟩))))⟩ = 0 :=
          (hρ.2 _).2 (hcut l).2
        rw [this]; exact M.zero_mem
      · exact Algebra.subset_adjoin ⟨Sum.inl ⟨j, hj⟩, rfl⟩
    · exact Algebra.subset_adjoin ⟨Sum.inr i, rfl⟩
  | algebraMap r =>
    have : ρ ⟨algebraMap vk.integer K r, hAξ (hPA (Subalgebra.algebraMap_mem _ r))⟩ = algebraMap vk.integer K' r := ρ.commutes r
    rw [this]
    exact M.algebraMap_mem (r : k)
  | add x w hx hw ihx ihw =>
    have : ρ ⟨x + w, hAξ (hPA (Subalgebra.add_mem _ hx hw))⟩ = ρ ⟨x, hAξ (hPA hx)⟩ + ρ ⟨w, hAξ (hPA hw)⟩ := by
      rw [← map_add]; rfl
    rw [this]; exact M.add_mem ihx ihw
  | mul x w hx hw ihx ihw =>
    have : ρ ⟨x * w, hAξ (hPA (Subalgebra.mul_mem _ hx hw))⟩ = ρ ⟨x, hAξ (hPA hx)⟩ * ρ ⟨w, hAξ (hPA hw)⟩ := by
      rw [← map_mul]; rfl
    rw [this]; exact M.mul_mem ihx ihw

end

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

set_option maxHeartbeats 1600000 in
theorem isNormal_residueImage (hB : SpecLocalizationProperties vk) {ξ R : Subalgebra vk.integer K} {ρ : ξ →ₐ[vk.integer] K'} (hRξ : R ≤ ξ) (hξR : ξ ∈ spec R)
    (hρ : IsResidueMap ξ ρ) {π : IdealSheaf vk K} {A' : Subalgebra vk.integer K} {c c' d : ℕ} {y : Fin c' → K} {W : Fin d → K} (b : Fin c ↪ Fin c')
    (h : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsLogChart π A' (r := 0) (fun i => i.elim0) Set.univ y W (1, 0)) (hRA : R ∈ spec A')
    (hcut : ∀ l, y (b l) ∈ nonunitsIn ξ) (hy : ∀ j, y j ∈ ξ) (hW : ∀ i, W i ∈ ξ) (hind : AlgebraicIndependent k (residuesOutsideCut ρ b hy hW)) :
    IsNormal (residueImage ρ R) := by
  classical
  have hkA := algebraMap_mem_of_isLogChart h
  have hch := h.1
  obtain ⟨hPA, hEt⟩ := h.2.2.1
  have hξA := hB.trans hRA hξR
  obtain ⟨-, hAξ, hfr⟩ := hB.spec_iff.1 hξA
  have hkξ : ∀ c : k, algebraMap k K c ∈ ξ := fun c => hAξ (hkA c)
  have hAR : A' ≤ R := (hB.spec_iff.1 hRA).2.1
  set F := residuesOutsideCut ρ b hy hW with hF
  set P := monoidTermAlgebra (vk := vk) (r := 0) (fun i => i.elim0) (Set.univ : Set (k × (Fin 0 → ℤ))) y W with hPdef
  set P₁ := Algebra.adjoin k (Set.range F) with hP₁
  haveI : IsIntegrallyClosed P₁ := IsIntegrallyClosed.of_equiv hind.aevalEquiv.toRingEquiv
  have key := residue_mem_adjoin_residuesOutsideCut hB hρ b h hξA hcut hy hW hPA
  letI : Algebra P A' := (Subalgebra.inclusion hPA).toRingHom.toAlgebra
  haveI : Algebra.Etale P A' := hEt
  let φ : A' →+* K' := ρ.toRingHom.comp (Subalgebra.inclusion hAξ).toRingHom
  have hφ : ∀ a : A', φ a = residueMapRestrict ρ hAξ a := fun _ => rfl
  let i2 : P →+* P₁ := (ρ.toRingHom.comp (Subalgebra.inclusion (hPA.trans hAξ)).toRingHom).codRestrict P₁ (fun p => key p.1 p.2)
  letI : Algebra P P₁ := i2.toAlgebra
  obtain ⟨χ, hχ⟩ := Desingularization.SemistableReduction.LevelIdeals.exists_tensorProduct_algHom_tmul_eq (P0 := P) (ChartRing := A') (P1 := P₁) (A2 := K') φ (fun _ => rfl)
  haveI : Algebra.Etale P₁ (P₁ ⊗[P] A') := inferInstance
  have hinj : Function.Injective (algebraMap P₁ K') := Subtype.val_injective
  have hgen : ∀ x : K', ∃ a s : A', φ s ≠ 0 ∧ x = φ a / φ s := by
    intro x
    obtain ⟨f, rfl⟩ := hρ.1 x
    obtain ⟨a, ha, s, hs, hsU, hf⟩ := hfr f f.2
    exact ⟨⟨a, ha⟩, ⟨s, hs⟩, residueMap_ne_zero_of_isUnitIn hρ ⟨s, hAξ hs⟩ hsU, residueMap_div hρ f ⟨a, hAξ ha⟩ ⟨s, hAξ hs⟩ hsU hf⟩
  have hχ1 : ∀ a : A', χ (1 ⊗ₜ a) = φ a := fun a => by rw [hχ, map_one, one_mul]
  have hT : Desingularization.SemistableReduction.LevelSubrings.ConstantsSubalgebra.ContainsConstants (residueImage ρ A') := Desingularization.SemistableReduction.LevelSubrings.FieldSubalgebra.containsConstants_image hkA hkξ ρ
  have hP₁T : ∀ z ∈ P₁, z ∈ residueImage ρ A' := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      rcases i with j | i
      · exact (mem_residueImage_iff hAξ).2 ⟨⟨y j.1, hPA (Algebra.subset_adjoin (Or.inl (Or.inr ⟨j.1, rfl⟩)))⟩, rfl⟩
      · exact (mem_residueImage_iff hAξ).2 ⟨⟨W i, hPA (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩))⟩, rfl⟩
    | algebraMap c => exact hT c
    | add x w _ _ hx hw => exact Subalgebra.add_mem _ hx hw
    | mul x w _ _ hx hw => exact Subalgebra.mul_mem _ hx hw
  have hrange : ∀ t : K', t ∈ χ.range ↔ t ∈ residueImage ρ A' := by
    intro t
    constructor
    · rintro ⟨w, rfl⟩
      change χ w ∈ residueImage ρ A'
      induction w using TensorProduct.induction_on with
      | zero => rw [map_zero]; exact Subalgebra.zero_mem _
      | tmul p a =>
        rw [hχ]
        exact Subalgebra.mul_mem _ (hP₁T p.1 p.2) (residueMapRestrict_mem_residueImage hAξ a)
      | add w w' hw hw' => rw [map_add]; exact Subalgebra.add_mem _ hw hw'
    · intro ht
      obtain ⟨a, rfl⟩ := (mem_residueImage_iff hAξ).1 ht
      exact ⟨1 ⊗ₜ a, hχ1 a⟩
  have hcl : ∀ x : K', IsIntegral (residueImage ρ A') x → x ∈ residueImage ρ A' := by
    intro x hx
    let ψ : residueImage ρ A' →+* χ.range :=
      { toFun := fun t => ⟨t, (hrange _).2 t.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hx' : IsIntegral χ.range x := by
      obtain ⟨p, hm, hp⟩ := hx
      refine ⟨p.map ψ, hm.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      exact hp
    refine (hrange x).1 (Desingularization.SemistableReduction.LevelSubrings.mem_algHom_range_of_isIntegral_of_etale χ hinj (fun z => ?_) x hx')
    obtain ⟨a, s, hs0, rfl⟩ := hgen z
    exact ⟨1 ⊗ₜ a, 1 ⊗ₜ s, by rw [hχ1]; exact hs0, by rw [hχ1, hχ1]⟩
  have hchart : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart (residueImage ρ A') := by
    refine ⟨?_, fun z => ?_, hcl⟩
    · rw [image_eq_map hAξ]
      exact Subalgebra.FG.map _ (Subalgebra.fg_top A' |>.2 hch.1)
    · obtain ⟨a, s, hs0, rfl⟩ := hgen z
      exact ⟨φ a, residueMapRestrict_mem_residueImage hAξ a, φ s, residueMapRestrict_mem_residueImage hAξ s, hs0, rfl⟩
  have hRloc := hB.spec_iff.1 hRA
  have hspec : residueImage ρ R ∈ spec (residueImage ρ A') := by
    refine hB.spec_iff.2 ⟨isLocalSubalgebra_image hRloc.1 hρ hRξ, ?_, ?_⟩
    · intro z hz
      obtain ⟨a, rfl⟩ := (mem_residueImage_iff hAξ).1 hz
      exact (mem_residueImage_iff hRξ).2 ⟨⟨a, hAR a.2⟩, rfl⟩
    · intro z hz
      obtain ⟨f, rfl⟩ := (mem_residueImage_iff hRξ).1 hz
      obtain ⟨a, ha, s, hs, hsu, hf⟩ := hRloc.2.2 f f.2
      refine ⟨residueMapRestrict ρ hAξ ⟨a, ha⟩, residueMapRestrict_mem_residueImage hAξ _, residueMapRestrict ρ hAξ ⟨s, hs⟩, residueMapRestrict_mem_residueImage hAξ _, ?_, ?_⟩
      · exact isUnitIn_residueMapRestrict hρ hRξ ⟨s, hAR hs⟩ hsu
      · exact residueMap_div hρ _ _ _ (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.IsUnitIn.mono hRξ hsu) hf
  exact (hB.pt ⟨residueImage ρ A', hchart, hspec⟩).2.1

end

end Desingularization.SemistableReduction.LevelIdeals.LogChartDimension

namespace Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.BlowupChartAlgebra
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Submodule
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem isNormal_and_trdeg_eq_of_isEtaleCutAt (hB : SpecLocalizationProperties vk) {O ξ R : Subalgebra vk.integer K} {ρ : ξ →ₐ[vk.integer] K'}
    (hR : R ∈ spec O) (hRξ : R ≤ ξ) (hξ : ξ ∈ spec O) (hρ : IsResidueMap ξ ρ) {c : ℕ}
    {π : IdealSheaf vk K} {Y : ModelSpace vk K} (hcut : IsEtaleCutAt π Y ξ R c) (x : Fin 0 → K) :
    IsNormal (residueImage ρ R) ∧ (∃ y : Fin c → K, closureIdeal ξ R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (Set.range x ∪ Set.range y) ∧
      IsMinimalGeneratingSystem ξ (Fin.append x y)) ∧
      Algebra.trdeg k K = ((0 + c : ℕ) : Cardinal.{u}) + Algebra.trdeg k K' := by
  have hξR : ξ ∈ spec R := hB.mid hξ (hB.spec_iff.1 hR).2.1 hRξ
  have hξl := (hB.spec_iff.1 hξR).1
  obtain ⟨A', c', d, y, W, b, hch, hRA, -, hcl⟩ := hcut
  have hξA := hB.trans hRA hξR
  have hAξ := (hB.spec_iff.1 hξA).2.1
  have hPA := hch.2.2.1.1
  have hy : ∀ j, y j ∈ ξ := fun j => hAξ (hPA (Algebra.subset_adjoin (Or.inl (Or.inr ⟨j, rfl⟩))))
  have hW : ∀ i, W i ∈ ξ := fun i => hAξ (hPA (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)))
  have hN : nonunitsIn ξ = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span ξ (Set.range fun l => y (b l)) := by
    rw [nonunitsIn_eq_span_closureIdeal hB hξl hξR hRξ, hcl]
    exact congrArg (fun M : Submodule ξ K => (M : Set K)) (span_span_eq_of_le hRξ)
  have hcut' : ∀ l, y (b l) ∈ nonunitsIn ξ := fun l => by rw [hN]; exact Submodule.subset_span ⟨l, rfl⟩
  obtain ⟨hno, hdim, htr, hind⟩ := Desingularization.SemistableReduction.LevelIdeals.LogChartDimension.isNoetherianRing_krullDim_trdeg_of_isLogChart hB hξR hρ b hch hRA hN hy hW
  haveI : IsLocalRing ξ := hB.loc_iff.1 hξl
  haveI := hno
  refine ⟨Desingularization.SemistableReduction.LevelIdeals.LogChartDimension.isNormal_residueImage hB hRξ hξR hρ b hch hRA hcut' hy hW hind, ⟨fun l => y (b l), ?_, ?_⟩, htr⟩
  · rw [Set.range_eq_empty x, Set.empty_union]; exact hcl
  · rw [Fin.append_left_nil x _ rfl]
    exact Desingularization.SemistableReduction.LevelIdeals.LogChartDimension.isMinimalGeneratingSystem_comp_equiv _ (finCongr (Nat.zero_add c))
      (Desingularization.SemistableReduction.LevelIdeals.LogChartDimension.isMinimalGeneratingSystem_of_ringKrullDim_eq hB ξ _ (fun l => hy (b l)) hN hdim)

end Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.BlowupChartAlgebra
