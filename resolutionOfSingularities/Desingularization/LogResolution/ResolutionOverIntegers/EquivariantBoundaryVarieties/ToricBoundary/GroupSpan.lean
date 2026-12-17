import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialLocalization
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim

section
variable {r : ℕ} (M : AddSubmonoid (Fin r → ℤ))

abbrev groupSpan : Submodule ℤ (Fin r → ℤ) := Submodule.span ℤ (M : Set (Fin r → ℤ))

def toGroupSpan : M →+ groupSpan M where
  toFun m := ⟨m, Submodule.subset_span m.2⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem toGroupSpan_injective : Function.Injective (toGroupSpan M) := by
  intro a b h
  exact Subtype.ext (congrArg (fun x : groupSpan M => (x : Fin r → ℤ)) h)

theorem exists_sub_eq_of_mem_groupSpan (g : Fin r → ℤ) (hg : g ∈ groupSpan M) : ∃ a ∈ M, ∃ b ∈ M, g = a - b := by
  induction hg using Submodule.span_induction with
  | mem x hx => exact ⟨x, hx, 0, M.zero_mem, by simp⟩
  | zero => exact ⟨0, M.zero_mem, 0, M.zero_mem, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    obtain ⟨a', ha', b', hb', rfl⟩ := hy
    exact ⟨a + a', M.add_mem ha ha', b + b', M.add_mem hb hb', by abel⟩
  | smul n x _ hx =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
    · exact ⟨m • a, AddSubmonoid.nsmul_mem M ha m, m • b, AddSubmonoid.nsmul_mem M hb m, by
        rw [smul_sub, natCast_zsmul, natCast_zsmul]⟩
    · exact ⟨m • b, AddSubmonoid.nsmul_mem M hb m, m • a, AddSubmonoid.nsmul_mem M ha m, by
        rw [smul_sub, neg_smul, neg_smul, natCast_zsmul, natCast_zsmul]; abel⟩

theorem exists_eq_toGroupSpan_sub (g : groupSpan M) : ∃ a b : M, g = toGroupSpan M a - toGroupSpan M b := by
  obtain ⟨a, ha, b, hb, h⟩ := exists_sub_eq_of_mem_groupSpan M g g.2
  exact ⟨⟨a, ha⟩, ⟨b, hb⟩, Subtype.ext h⟩

noncomputable abbrev groupRank : ℕ := Module.finrank ℤ (groupSpan M)

noncomputable def groupSpanBasis : Module.Basis (Fin (groupRank M)) ℤ (groupSpan M) := Module.finBasis ℤ (groupSpan M)

noncomputable def basisCombination : (Fin (groupRank M) →₀ ℕ) →+ groupSpan M :=
  (groupSpanBasis M).repr.symm.toLinearMap.toAddMonoidHom.comp (Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ))

theorem basisCombination_injective : Function.Injective (basisCombination M) := by
  intro a b h
  have h1 := (groupSpanBasis M).repr.symm.injective h
  ext i
  have := congrArg (fun f : Fin (groupRank M) →₀ ℤ => f i) h1
  simpa using this

theorem exists_eq_basisCombination_sub (g : groupSpan M) : ∃ a b : Fin (groupRank M) →₀ ℕ, g = basisCombination M a - basisCombination M b := by
  set c := (groupSpanBasis M).repr g
  refine ⟨c.mapRange Int.toNat (by simp), (-c).mapRange Int.toNat (by simp), ?_⟩
  apply (groupSpanBasis M).repr.injective
  simp only [basisCombination, AddMonoidHom.coe_comp, Function.comp_apply, map_sub]
  ext i
  simp [c, Int.toNat_sub_toNat_neg]
end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim
