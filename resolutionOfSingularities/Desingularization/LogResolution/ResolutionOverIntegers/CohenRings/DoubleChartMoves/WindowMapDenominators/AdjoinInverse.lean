import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.BlowupChartExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.AdjoinVariables

universe u

variable {k L : Type u} [CommRing k] [Field L] [Algebra k L]

def adjoinInv (B : Subalgebra k L) (x : L) : Subalgebra k L := Algebra.adjoin k ((B : Set L) ∪ {x⁻¹})

theorem exists_ringHom_adjoinInv_extend (B : Subalgebra k L) {Q : Type u} [CommRing Q] (θ : B →+* Q) {x : L} (hx : x ∈ B) (hx0 : x ≠ 0)
    (hθ : IsUnit (θ ⟨x, hx⟩)) :
    ∃ θ' : adjoinInv B x →+* Q, ∀ (b : L) (hb : b ∈ B) (hb' : b ∈ adjoinInv B x), θ' ⟨b, hb'⟩ = θ ⟨b, hb⟩ := by
  let ub : B := ⟨x, hx⟩
  let Lc := Localization.Away ub
  have hvu : IsUnit ((B.val : B →+* L) ub) := Ne.isUnit hx0
  let ℓ : Lc →+* L := IsLocalization.Away.lift ub hvu
  have hℓ : ∀ b : B, ℓ (algebraMap B Lc b) = b := fun b => IsLocalization.lift_eq _ b
  have hinj : Function.Injective ℓ := by
    refine (injective_iff_map_eq_zero ℓ).2 fun y hy => ?_
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers ub) y
    have h1 := congrArg ℓ (IsLocalization.mk'_spec Lc a s)
    rw [map_mul, hy, zero_mul, hℓ] at h1
    have ha : a = 0 := Subtype.ext h1.symm
    rw [ha]
    exact IsLocalization.mk'_zero _
  have hinv : ℓ (IsLocalization.Away.invSelf ub) = x⁻¹ := by
    have h1 : ℓ (algebraMap B Lc ub * IsLocalization.Away.invSelf ub) = 1 := by
      rw [IsLocalization.Away.mul_invSelf, map_one]
    rw [map_mul, hℓ] at h1
    exact eq_inv_of_mul_eq_one_right h1
  have hsub : ∀ y ∈ adjoinInv B x, y ∈ ℓ.range := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with hy | hy
      · exact ⟨algebraMap B Lc ⟨y, hy⟩, hℓ _⟩
      · rw [Set.mem_singleton_iff] at hy
        exact ⟨_, hy ▸ hinv⟩
    | algebraMap c => exact ⟨algebraMap B Lc (algebraMap k B c), by rw [hℓ]; rfl⟩
    | add y z _ _ hy hz => exact ℓ.range.add_mem hy hz
    | mul y z _ _ hy hz => exact ℓ.range.mul_mem hy hz
  let eℓ : Lc ≃+* ℓ.range := RingEquiv.ofBijective ℓ.rangeRestrict
    ⟨fun a b h => hinj (congrArg Subtype.val h), ℓ.rangeRestrict_surjective⟩
  let ψC : adjoinInv B x →+* ℓ.range :=
    { toFun := fun y => ⟨y, hsub y.1 y.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  refine ⟨(IsLocalization.Away.lift ub hθ).comp (eℓ.symm.toRingHom.comp ψC), fun b hb hb' => ?_⟩
  have e1 : ψC ⟨b, hb'⟩ = eℓ (algebraMap B Lc ⟨b, hb⟩) := Subtype.ext (hℓ ⟨b, hb⟩).symm
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, e1,
    RingEquiv.symm_apply_apply]
  exact IsLocalization.lift_eq _ _

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.AdjoinVariables
