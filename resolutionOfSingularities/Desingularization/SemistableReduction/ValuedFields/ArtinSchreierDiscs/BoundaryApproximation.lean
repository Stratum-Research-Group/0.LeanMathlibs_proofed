import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.FrobeniusCommonDenominator
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

variable (k : Type u) [Field k] (p : ℕ)

def ExistsBoundaryApproximation : Prop := ∀ (P : Type u) [NormedField P] [IsUltrametricDist P] [Algebra k P] (j : ℕ)
    (β : Fin j → series j P) (i : Fin j) (lam : P), LargeAction k P → (∀ m, IsBounded (β m)) →
    (∀ (E : FieldExtensionData k P) (a a' : Fin j → E.Q), IsInDomain a → IsInDomain a' →
      (∀ m, evalAt a (map (E.i : P →+* E.Q) (β m)) = evalAt a' (map (E.i : P →+* E.Q) (β m))) → a = a') →
    ∀ (E : FieldExtensionData k P) (b₀ : E.Q) (a : Fin j → E.Q), IsInDomain a →
      (∀ m, evalAt a (map (E.i : P →+* E.Q) (β m)) =
        E.i (constantCoeff (β m)) + if m = i then E.i lam * b₀ else 0) →
      ∀ ε : ℝ, 0 < ε → ∃ (e : ℕ) (T : E.Q) (G : Fin j → Polynomial P) (H : Polynomial P),
        T ^ p ^ e = b₀ ∧ H.eval₂ (E.i : P →+* E.Q) T ≠ 0 ∧
        ∀ m, ‖a m - (G m).eval₂ (E.i : P →+* E.Q) T / H.eval₂ (E.i : P →+* E.Q) T‖ ≤ ε

open Desingularization.SemistableReduction.RegularModels.UniversalSplitting.RationalApproximation in
theorem existsBoundaryApproximation_of_invariantUnderInversion {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hI : InvariantUnderInversion k p) : ExistsBoundaryApproximation k p := by
  intro P _ _ _ j β i lam hBig _ hinj E b₀ a ha hev ε hε
  have : IsAlgClosed P := hBig.ac
  have : IsAlgClosed E.Q := E.big.ac
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : CharP E.Q p := charP_of_injective_algebraMap (algebraMap k E.Q).injective p
  set M : IntermediateField k E.Q := IntermediateField.adjoin k (Set.range E.i ∪ {b₀}) with hM
  have hfix : ∀ h : E.Q ≃ₐ[k] E.Q, IsIsoOver (M : Set E.Q) h → ∀ m, h (a m) = a m := by
    intro h hh
    have hfi : ∀ x, h ((E.i : P →+* E.Q) x) = (E.i : P →+* E.Q) x := fun x =>
      hh.2 _ (IntermediateField.subset_adjoin _ _ (Or.inl ⟨x, rfl⟩))
    have hb : h b₀ = b₀ := hh.2 _ (IntermediateField.subset_adjoin _ _ (Or.inr rfl))
    have := hinj E (fun m => h (a m)) a (fun m => by simpa [hh.1] using ha m) ha (fun m => by
      rw [← equiv_evalAt (E.i : P →+* E.Q) h hh.1 hfi, hev m, map_add]
      have h1 := hfi (constantCoeff (β m))
      have h2 := hfi lam
      simp only [AlgHom.coe_toRingHom] at h1 h2
      rw [h1]
      split_ifs
      · rw [map_mul, h2, hb]
      · rw [map_zero])
    exact fun m => congrFun this m
  have hx : ∀ m, ∃ (x : E.Q) (e : ℕ), x ^ p ^ e ∈ M ∧ ‖a m - x‖ ≤ ε := fun m =>
    hI E.Q E.big M (a m) 0 ε hε (fun h hh => by rw [hfix h hh m, sub_self, norm_zero])
  choose x e hxM hxd using hx
  set e0 := Finset.univ.sup e
  have hxM' : ∀ m, x m ^ p ^ e0 ∈ M := by
    intro m
    have hle : e m ≤ e0 := Finset.le_sup (Finset.mem_univ m)
    have : x m ^ p ^ e0 = (x m ^ p ^ e m) ^ p ^ (e0 - e m) := by
      rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' hle]
    rw [this]
    exact pow_mem (hxM m) _
  obtain ⟨T, hT⟩ := IsAlgClosed.exists_pow_nat_eq b₀ (pow_pos (Fact.out : p.Prime).pos e0)
  have hr : ∀ m, ∃ G0 H0 : Polynomial P, H0.eval₂ (E.i : P →+* E.Q) b₀ ≠ 0 ∧
      x m ^ p ^ e0 = G0.eval₂ (E.i : P →+* E.Q) b₀ / H0.eval₂ (E.i : P →+* E.Q) b₀ :=
    fun m => adjoin_rat E.i b₀ (hxM' m)
  choose G0 H0 hH0 hGH using hr
  have hr2 : ∀ m, ∃ G1 H1 : Polynomial P, H1.eval₂ (E.i : P →+* E.Q) T ≠ 0 ∧
      x m = G1.eval₂ (E.i : P →+* E.Q) T / H1.eval₂ (E.i : P →+* E.Q) T := by
    intro m
    obtain ⟨G1, hG1⟩ := frobenius_isRoot (p := p) (E.i : P →+* E.Q) T e0 (G0 m)
    obtain ⟨H1, hH1⟩ := frobenius_isRoot (p := p) (E.i : P →+* E.Q) T e0 (H0 m)
    rw [hT] at hG1 hH1
    have hne : H1.eval₂ (E.i : P →+* E.Q) T ≠ 0 := by
      intro h0
      apply hH0 m
      rw [← hH1, h0, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
    refine ⟨G1, H1, hne, frobenius_injective (p := p) e0 ?_⟩
    rw [div_pow, hG1, hH1, hGH m]
  choose G1 H1 hH1 hx1 using hr2
  obtain ⟨G, H, hH, hGx⟩ := exists_common_denominator (E.i : P →+* E.Q) T x G1 H1 hH1 hx1
  exact ⟨e0, T, G, H, hT, hH, fun m => by rw [← hGx m]; exact hxd m⟩

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting
