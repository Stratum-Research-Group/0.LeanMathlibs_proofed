import LargeCharacteristic.PowerSeriesPIndependent
import LargeCharacteristic.Foundations.PBasisLifting
import LargeCharacteristic.Foundations.Cohen
import LargeCharacteristic.Foundations.Substitution

namespace LargeCharacteristic

open IsLocalRing MvPowerSeries

section Map

variable {p : ℕ} {R S : Type*} [CommRing R] [CommRing S] {ι : Type*}

theorem RegularPIndependent.isPBasis_map (hp : p ≠ 0) (e : R ≃+* S) {b : ι → R}
    (hb : IsPBasis p b) : IsPBasis p (fun i => e (b i)) := by
  refine ⟨PBasis.isPIndependent_of_injective hp (e.symm : S →+* R) e.symm.injective ?_, ?_⟩
  · have : ((e.symm : S →+* R) ∘ fun i => e (b i)) = b := by funext i; simp
    rw [this]
    exact hb.isPIndependent
  · intro y
    obtain ⟨a, ha, hay⟩ := hb.isPGenerating (e.symm y)
    refine ⟨a.mapRange e (map_zero e), fun μ hμ => ha μ (Finsupp.support_mapRange hμ), ?_⟩
    have := PBasis.map_combination hp (e : R →+* S) b a
    rw [hay] at this
    simp only [RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply] at this
    rw [this]
    rfl

end Map

variable {p : ℕ} [Fact p.Prime]

theorem RegularPIndependent.charP_residueField {R : Type*} [CommRing R] [IsLocalRing R]
    [CharP R p] : CharP (ResidueField R) p := by
  rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime), ← map_natCast (residue R),
    CharP.cast_eq_zero, map_zero]

theorem RegularPIndependent.isPIndependent {R : Type*} [CommRing R] [IsRegularLocalRing R]
    [CharP R p] {J : Type*} (F₀ : J → R) (hF₀ : IsPBasis p fun j => residue R (F₀ j)) {h : ℕ}
    (z : Fin h → R) (hz : Ideal.span (Set.range z) = maximalIdeal R)
    (hdim : ringKrullDim R = h) : IsPIndependent p (Sum.elim F₀ z) := by
  classical
  have hp := (Fact.out : p.Prime)
  set Rh := AdicCompletion (maximalIdeal R) R
  have hfg := (maximalIdeal R).fg_of_isNoetherianRing
  have : IsNoetherianRing Rh := completion_isNoetherianRing R p
  let θ : R →+* Rh := algebraMap R Rh
  have hθinj : Function.Injective θ := by
    intro x y hxy
    change algebraMap R (AdicCompletion (maximalIdeal R) R) x =
      algebraMap R (AdicCompletion (maximalIdeal R) R) y at hxy
    rw [AdicCompletion.algebraMap_apply, AdicCompletion.algebraMap_apply] at hxy
    exact AdicCompletion.of_injective (maximalIdeal R) R hxy
  have : CharP Rh p := charP_of_injective_ringHom hθinj p
  have : CharP (ResidueField Rh) p := RegularPIndependent.charP_residueField
  have : CharP (ResidueField R) p := RegularPIndependent.charP_residueField
  have hbij := AdicCompletion.residueField_map_bijective_of_fg hfg
  let rmap : ResidueField R ≃+* ResidueField Rh :=
    RingEquiv.ofBijective (ResidueField.map θ) hbij
  have hκ : IsPBasis p fun j => residue Rh (θ (F₀ j)) := by
    have := RegularPIndependent.isPBasis_map hp.ne_zero rmap hF₀
    convert this using 2 with j
    simp [rmap, ResidueField.map_residue]
  obtain ⟨ι, ⟨hι1, hι2⟩, -⟩ := hκ.existsUnique_lift (maximalIdeal Rh) (RingHom.id _)
    (fun j => θ (F₀ j)) (fun j => rfl)
  have hι : ∀ c, residue Rh (ι c) = c := fun c => congrArg (fun f => f c) hι1
  have hzm : ∀ i, θ (z i) ∈ maximalIdeal Rh := by
    intro i
    rw [AdicCompletion.maximalIdeal_eq_map]
    exact Ideal.mem_map_of_mem _ (hz ▸ Ideal.subset_span ⟨i, rfl⟩)
  obtain ⟨Φ, ⟨hΦ, hΦX, -⟩, -⟩ := substitution_existsUnique ι (maximalIdeal Rh)
    (fun i => θ (z i)) hzm
  have hdimh : ringKrullDim Rh = h := by rw [completion_ringKrullDim R p, hdim]
  have hspan : Ideal.span (Set.range fun i => θ (z i)) = maximalIdeal Rh := by
    have h1 : Ideal.map θ (Ideal.span (Set.range z)) =
        Ideal.span (Set.range fun i => θ (z i)) := by
      rw [Ideal.map_span, ← Set.range_comp]
      rfl
    rw [← h1, hz]
    exact AdicCompletion.maximalIdeal_eq_map.symm
  have hbijΦ := cohen_bijective ι hι hdimh (fun i => θ (z i)) hspan Φ hΦ hΦX
  let Ψ : MvPowerSeries (Fin h) (ResidueField Rh) ≃+* Rh := RingEquiv.ofBijective Φ hbijΦ
  refine PBasis.isPIndependent_of_injective hp.ne_zero (Ψ.symm.toRingHom.comp θ)
    (fun x y hxy => hθinj (Ψ.symm.injective hxy)) ?_
  have hfam : (Ψ.symm.toRingHom.comp θ) ∘ Sum.elim F₀ z =
      Sum.elim (fun j => (C (residue Rh (θ (F₀ j))) : MvPowerSeries (Fin h) (ResidueField Rh)))
        (fun i => X i) := by
    funext x
    rcases x with j | i
    · apply Ψ.injective
      show Ψ (Ψ.symm (θ (F₀ j))) = Ψ (C (residue Rh (θ (F₀ j))))
      rw [RingEquiv.apply_symm_apply]
      change θ (F₀ j) = Φ (C (residue Rh (θ (F₀ j))))
      rw [← RingHom.comp_apply, hΦ, hι2]
    · apply Ψ.injective
      show Ψ (Ψ.symm (θ (z i))) = Ψ (X i)
      rw [RingEquiv.apply_symm_apply]
      change θ (z i) = Φ (X i)
      rw [hΦX]
  rw [hfam]
  exact PowerSeriesPIndependent.isPIndependent hκ.isPIndependent

end LargeCharacteristic
