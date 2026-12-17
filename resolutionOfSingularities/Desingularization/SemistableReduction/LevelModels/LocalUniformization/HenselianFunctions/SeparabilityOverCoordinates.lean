import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ImageSubalgebraTransport
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
namespace SeriesTransport
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LawPowerSeriesCoefficients
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} (Q : L →ₐ[k] Ω)

theorem apply_eval_map {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] (P : Polynomial R) (φ : R →+* S)
    (ψ : S →+* T) (x : S) : ψ ((P.map φ).eval x) = (P.map (ψ.comp φ)).eval (ψ x) := by
  rw [Polynomial.eval_map, Polynomial.eval_map, Polynomial.hom_eval₂]

theorem adjoin_range_coord_le (A : FormalFlow L) : IntermediateField.adjoin k (Set.range fun i => ((A.tt i : L) : Ω)) ≤ L := by
  rw [IntermediateField.adjoin_le_iff]
  rintro _ ⟨i, rfl⟩
  exact (A.tt i).2

theorem isSeparable_over_adjoin_range_coord (A : FormalFlow L) (f' : Q.fieldRange) :
    IsSeparable (IntermediateField.adjoin k (Set.range fun i => ((equivFieldRange Q (A.tt i) : Q.fieldRange) : Ω))) (f' : Ω) := by
  set K0 := IntermediateField.adjoin k (Set.range fun i => ((A.tt i : L) : Ω))
  set K0' := IntermediateField.adjoin k (Set.range fun i => ((equivFieldRange Q (A.tt i) : Q.fieldRange) : Ω))
  have hK0L := adjoin_range_coord_le A
  let M : IntermediateField k Ω :=
    { carrier := {x | ∃ hx : x ∈ L, Q ⟨x, hx⟩ ∈ K0'}
      mul_mem' := by
        rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
        exact ⟨mul_mem hx hy, by
          have : (⟨x * y, mul_mem hx hy⟩ : L) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
          rw [this, map_mul]; exact mul_mem hx' hy'⟩
      add_mem' := by
        rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
        exact ⟨add_mem hx hy, by
          have : (⟨x + y, add_mem hx hy⟩ : L) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
          rw [this, map_add]; exact add_mem hx' hy'⟩
      algebraMap_mem' := fun c => ⟨_root_.algebraMap_mem L c, by
        have : (⟨algebraMap k Ω c, _root_.algebraMap_mem L c⟩ : L) = algebraMap k L c := rfl
        rw [this, AlgHom.commutes]; exact _root_.algebraMap_mem K0' c⟩
      inv_mem' := by
        rintro x ⟨hx, hx'⟩
        exact ⟨inv_mem hx, by
          have : (⟨x⁻¹, inv_mem hx⟩ : L) = (⟨x, hx⟩ : L)⁻¹ := rfl
          rw [this, map_inv₀]; exact inv_mem hx'⟩ }
  have hK0M : K0 ≤ M := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact ⟨(A.tt i).2, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
  let ι : K0 →+* L :=
    { toFun := fun c => ⟨c, hK0L c.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hσ : ∀ c : K0, Q (ι c) ∈ K0' := fun c => (hK0M c.2).2
  let σ : K0 →+* K0' :=
    { toFun := fun c => ⟨Q (ι c), hσ c⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun a b => Subtype.ext (by simp) }
  obtain ⟨f, rfl⟩ : ∃ f, equivFieldRange Q f = f' := ⟨(equivFieldRange Q).symm f', by simp⟩
  have hsep := A.sepAlg f
  have hq : ((minpoly K0 (f : Ω)).map σ).Separable :=
    Polynomial.Separable.map (show (minpoly K0 (f : Ω)).Separable from hsep)
  have hL0 : (minpoly K0 (f : Ω)).eval₂ ι f = 0 := by
    apply Subtype.val_injective
    have h1 := Polynomial.hom_eval₂ (minpoly K0 (f : Ω)) ι L.val.toRingHom f
    have h2 : L.val.toRingHom.comp ι = algebraMap K0 Ω := by ext; rfl
    rw [h2, ← Polynomial.aeval_def] at h1
    exact h1.trans (minpoly.aeval K0 (f : Ω))
  have h0 : Polynomial.aeval ((equivFieldRange Q f : Q.fieldRange) : Ω) ((minpoly K0 (f : Ω)).map σ) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hc : (algebraMap K0' Ω).comp σ = (Q : L →+* Ω).comp ι := by ext; rfl
    rw [hc, coe_equivFieldRange]
    have := Polynomial.hom_eval₂ (minpoly K0 (f : Ω)) ι (Q : L →+* Ω) f
    rw [hL0, map_zero] at this
    exact this.symm
  exact hq.of_dvd (minpoly.dvd _ _ h0)

end SeriesTransport
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
