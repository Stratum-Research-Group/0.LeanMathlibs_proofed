import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.JacobianCriterion
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.Fibrations
open MvPowerSeries
open scoped Cardinal

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.PartialDerivatives
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

variable {p : ℕ} [hp : Fact p.Prime]

section
variable {P : Type u} [NormedField P] {j : ℕ} (K' : Subfield P)

def baseLift (f : series j P) (hf : ∀ I, coeff I f ∈ K') : MvPowerSeries (Fin j) K' := fun I => ⟨coeff I f, hf I⟩

lemma map_lift_zero (f : series j P) (hf : ∀ I, coeff I f ∈ K') : map K'.subtype (baseLift K' f hf) = f := by
  ext I; rw [coeff_map]; rfl

lemma map_sub_injective {A B : MvPowerSeries (Fin j) K'} (h : map K'.subtype A = map K'.subtype B) : A = B := by
  ext I
  have := congrArg (coeff I) h
  rw [coeff_map, coeff_map] at this
  exact this

lemma map_const {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (g : MvPowerSeries (Fin j) R) :
    constantCoeff (map f g) = f (constantCoeff g) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply]

noncomputable def baseTaylorExpansion (tay' : K' →+* series j P) (h5 : ∀ x I, coeff I (tay' x) ∈ K') : K' →+* MvPowerSeries (Fin j) K' where
  toFun x := baseLift K' (tay' x) (h5 x)
  map_one' := map_sub_injective K' (by rw [map_lift_zero, map_one, map_one])
  map_mul' x y := map_sub_injective K' (by
    rw [map_lift_zero, map_mul (map K'.subtype), map_lift_zero, map_lift_zero, map_mul])
  map_zero' := map_sub_injective K' (by rw [map_lift_zero, map_zero, map_zero])
  map_add' x y := map_sub_injective K' (by
    rw [map_lift_zero, map_add (map K'.subtype), map_lift_zero, map_lift_zero, map_add])

lemma map_expansion_zero (tay' : K' →+* series j P) (h5 : ∀ x I, coeff I (tay' x) ∈ K') (x : K') :
    map K'.subtype (baseTaylorExpansion K' tay' h5 x) = tay' x := map_lift_zero K' _ _
end

section
variable {k : Type u} [Field k] {P : Type u} [NormedField P] [IsUltrametricDist P] [Algebra k P]
  {j : ℕ} (K' : Subfield P) (u : Fin j → K') (tay' : K' →+* series j P)

lemma supNorm_expansion (hc : ∀ x, constantCoeff (tay' x) = x)
    (hle : ∀ x I, ‖coeff I (tay' x)‖ ≤ ‖(x : P)‖) (x : K') : supNorm (tay' x) = ‖(x : P)‖ := by
  apply le_antisymm (supNorm_le (norm_nonneg _) (hle x))
  have := norm_coeff_le_supNorm ⟨‖(x : P)‖, hle x⟩ 0
  rwa [coeff_zero_eq_constantCoeff_apply, hc] at this

theorem generator_conj [CharP P p] (hBig : LargeAction k P) (hUE : HullDynamics.universalExtension.{u}) (hBE : HullDynamics.largeExtension k)
    (hu : decomposition p u) (h5 : ∀ x I, coeff I (tay' x) ∈ K')
    (hc : ∀ x, constantCoeff (tay' x) = x) (hu' : ∀ m, tay' (u m) = C (u m : P) + X m)
    (hle : ∀ x I, ‖coeff I (tay' x)‖ ≤ ‖(x : P)‖) (G : GlobalFrame p j P) :
    ∃ (Q : Type u) (_ : NormedField Q) (_ : IsUltrametricDist Q) (_ : Algebra k Q)
      (ξ : G.E →+* Q) (g : Q ≃+* Q), LargeAction k Q ∧ (∀ x, ‖ξ x‖ = ‖x‖) ∧ (∀ x, ‖g x‖ = ‖x‖) ∧
      ∀ (x : K') (hx : tay' x ∈ G.O), map ξ (G.taylor (G.ψ ⟨tay' x, hx⟩)) =
        map (g : Q →+* Q) (map ((ξ.comp G.ψ).comp (algebraMap P G.O)) (tay' x)) := by
  have hO : ∀ x, tay' x ∈ G.O := fun x => (G.O_eq _).2 ⟨_, hle x⟩
  have hpO : ((p : ℕ) : G.O) = 0 := by
    rw [← map_natCast (algebraMap P G.O) p, CharP.cast_eq_zero, map_zero]
  have : CharP G.E p :=
    (CharP.charP_iff_prime_eq_zero hp.out).2 (by rw [← map_natCast G.ψ p, hpO, map_zero])
  have hAlgC : ∀ c : P, ((algebraMap P G.O c : G.O) : series j P) = C c := fun c =>
    algebraMap_powerSeries (Fin j) P c
  let T : K' →+* G.O := tay'.codRestrict G.O hO
  let θ : K' →+* G.E := G.ψ.comp T
  let T₀ := baseTaylorExpansion K' tay' h5
  have hT₀c : ∀ y, constantCoeff (T₀ y) = y := fun y => Subtype.ext (by
    have h := map_const K'.subtype (T₀ y)
    rw [map_expansion_zero, hc] at h
    exact h.symm)
  have hT₀u : ∀ m, T₀ (u m) = C (u m) + X m := fun m =>
    map_sub_injective K' (by rw [map_expansion_zero, hu', map_add, map_C, map_X]; rfl)
  have hac := hBig.ac
  have hperf : G.taylor.comp (G.ψ.comp (algebraMap P G.O)) = (C : G.E →+* series j G.E).comp (G.ψ.comp (algebraMap P G.O)) :=
    hom_ext_of_perfect (p := p) (fun x => IsAlgClosed.exists_pow_nat_eq x hp.out.pos) _ _
      (fun y => by simp only [RingHom.comp_apply, G.taylor_coeff, constantCoeff_C])
  have hTu : ∀ m, T (u m) = algebraMap P G.O (u m) + G.u m := fun m => Subtype.ext (by
    show tay' (u m) = _
    rw [hu', Subalgebra.coe_add, hAlgC, G.u_eq])
  have hF : G.taylor.comp θ = (map θ).comp T₀ := by
    refine hom_ext_of_decomposition (p := p) hu _ _ (fun y => ?_) (fun m => ?_)
    · show constantCoeff (G.taylor (θ y)) = constantCoeff (map θ (T₀ y))
      rw [G.taylor_coeff, map_const, hT₀c]
    · show G.taylor (G.ψ (T (u m))) = map θ (T₀ (u m))
      have h1 := RingHom.congr_fun hperf (u m : P)
      simp only [RingHom.comp_apply] at h1
      have h2 : θ (u m) = G.ψ (algebraMap P G.O (u m)) + G.ψ (G.u m) := by
        show G.ψ (T (u m)) = _; rw [hTu, map_add]
      rw [hT₀u, map_add, map_C, map_X, h2, hTu, map_add, map_add, G.taylor_unit, h1, map_add]
      abel
  letI : Algebra k G.E := (G.ψ.comp ((algebraMap P G.O).comp (algebraMap k P))).toAlgebra
  obtain ⟨Q, _, _, _, ξ', hQ, hξ, hcard⟩ := hBE G.E (max Cardinal.aleph0 (Cardinal.mk P))
  let ξ : G.E →+* Q := ξ'.toRingHom
  let ι : K' →+* Q := (ξ.comp G.ψ).comp ((algebraMap P G.O).comp K'.subtype)
  let e := ι.rangeRestrictFieldEquiv
  let σ : ι.fieldRange →+* Q := (ξ.comp θ).comp e.symm.toRingHom
  have hσ : ∀ x, σ (e x) = ξ (θ x) := by
    intro x; show ξ (θ (e.symm (e x))) = _; rw [e.symm_apply_apply]
  have he : ∀ x, ((e x : ι.fieldRange) : Q) = ι x := fun x => rfl
  have hιn : ∀ x : K', ‖ι x‖ = ‖(x : P)‖ := by
    intro x; show ‖ξ' (G.ψ (algebraMap P G.O x))‖ = _
    rw [hξ, G.iso, hAlgC, supNorm_C]
  have hθn : ∀ x : K', ‖ξ (θ x)‖ = ‖(x : P)‖ := by
    intro x; show ‖ξ' (G.ψ (T x))‖ = _
    rw [hξ, G.iso]; exact supNorm_expansion K' tay' hc hle x
  have hMax : HullDynamics.IsMaximallyComplete Q := ⟨hQ.ac, hQ.sph, hQ.onto⟩
  have hcardM : Cardinal.mk ι.fieldRange < Cardinal.mk (residue Q) :=
    calc Cardinal.mk ι.fieldRange = Cardinal.mk K' := (Cardinal.mk_congr e.toEquiv).symm
      _ ≤ Cardinal.mk P := Cardinal.mk_subtype_le _
      _ ≤ max Cardinal.aleph0 (Cardinal.mk P) := le_max_right _ _
      _ < _ := hcard
  obtain ⟨g, hg, hgM⟩ := hUE Q hMax ι.fieldRange σ
    (fun y => by obtain ⟨x, rfl⟩ := e.surjective y; rw [hσ, he, hθn, hιn])
    (Or.inl ⟨(le_max_left _ _).trans_lt hcard, hcardM⟩)
  have hgι : ∀ x : K', g (ι x) = ξ (θ x) := fun x => by
    have := hgM (e x); rw [he, hσ] at this; exact this
  refine ⟨Q, inferInstance, inferInstance, inferInstance, ξ, g, hQ, hξ, hg, fun x hx => ?_⟩
  have h1 : G.taylor (θ x) = map θ (T₀ x) := RingHom.congr_fun hF x
  show map ξ (G.taylor (θ x)) = _
  rw [h1, ← map_expansion_zero K' tay' h5 x]
  ext I
  simp only [coeff_map]
  exact (hgι _).symm
end

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.PartialDerivatives
