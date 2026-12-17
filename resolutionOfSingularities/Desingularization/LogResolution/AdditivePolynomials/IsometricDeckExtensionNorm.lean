import Desingularization.LogResolution.AdditivePolynomials.SubfieldOrthonormalBasisExistence
open scoped NNReal
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.FiberAtZero
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n j : ℕ}
  {t : Fin n → K} {hj : j ≤ n} {Y : DescentLevel p η t j hj .top}

lemma norm_sum_apply_mul_of_isIsometricExtensionOfDeck {δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} {d : Y.Kj ≃+* Y.Kj} (hd : IsIsometricExtensionOfDeck Y δ₀ d) {ι : Type*} [Fintype ι]
    (c : ι → Y.Kj) (h : ι → Y.S.M) :
    ‖∑ i, (d (c i) : P) * η (h i)‖ = ‖∑ i, (c i : P) * η (h i)‖ := by
  let e := Fintype.equivFin ι
  have := hd.2.2 (Fintype.card ι) (fun s => c (e.symm s)) (fun s => h (e.symm s))
  rwa [e.symm.sum_comp (fun i => (d (c i) : P) * η (h i)), e.symm.sum_comp (fun i => (c i : P) * η (h i))] at this

lemma norm_apply_of_isIsometricExtensionOfDeck {δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hdisp : displacement δ₀ < 1) {d : Y.Kj ≃+* Y.Kj} (hd : IsIsometricExtensionOfDeck Y δ₀ d) (x : Y.Kj) :
    ‖(d x : P)‖ = ‖(x : P)‖ := norm_eq_of_norm_sub_le_mul hdisp (hd.2.1 x)

noncomputable def SubfieldOrthonormalBasis.map {δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hdisp : displacement δ₀ < 1) {d : Y.Kj ≃+* Y.Kj}
    (hd : IsIsometricExtensionOfDeck Y δ₀ d) {r : ℕ} {h : Fin r → Y.S.M} (O : SubfieldOrthonormalBasis Y h) : SubfieldOrthonormalBasis Y h where
  t' := O.t'
  ι := O.ι
  A := fun l l' => d (O.A l l')
  b := fun l => ∑ l', (d (O.A l l') : P) * η (h (O.ι l'))
  hb := fun _ => rfl
  orth := by
    refine ⟨fun l => ?_, fun c hc l => ?_⟩
    · rw [norm_sum_apply_mul_of_isIsometricExtensionOfDeck hd (fun l' => O.A l l') (fun l' => h (O.ι l')), ← O.hb l]; exact O.orth.1 l
    · let c' : Fin O.t' → Y.Kj := fun l => d.symm ⟨c l, hc l⟩
      have hcc : ∀ l, (d (c' l) : P) = c l := fun l => by simp [c']
      have e1 : ∑ l, c l * ∑ l', (d (O.A l l') : P) * η (h (O.ι l')) =
          ∑ q : Fin O.t' × Fin O.t', (d (c' q.1 * O.A q.1 q.2) : P) * η (h (O.ι q.2)) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l' _ => ?_
        rw [map_mul, Subfield.coe_mul, hcc]; ring
      have e2 : ∑ q : Fin O.t' × Fin O.t', ((c' q.1 * O.A q.1 q.2 : Y.Kj) : P) * η (h (O.ι q.2)) =
          ∑ l, (c' l : P) * O.b l := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [O.hb l, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l' _ => ?_
        rw [Subfield.coe_mul]; ring
      rw [e1, norm_sum_apply_mul_of_isIsometricExtensionOfDeck hd (fun q : Fin O.t' × Fin O.t' => c' q.1 * O.A q.1 q.2)
        (fun q : Fin O.t' × Fin O.t' => h (O.ι q.2)), e2]
      calc ‖c l‖ = ‖(c' l : P)‖ := by rw [← hcc l, norm_apply_of_isIsometricExtensionOfDeck hdisp hd]
        _ ≤ _ := O.orth.2 (fun l => (c' l : P)) (fun l => (c' l).2) l
  B := fun s l => d ⟨O.B s l, O.hB s l⟩
  hB := fun s l => (d ⟨O.B s l, O.hB s l⟩).2
  hBe := fun s => by
    have hsplit : ∀ (f : Fin O.t' → P) (g : Fin O.t' → Fin O.t' → P),
        ∑ q : Fin O.t' × Fin O.t', -(f q.1 * g q.1 q.2) * η (h (O.ι q.2)) =
          -∑ l, f l * ∑ l', g l l' * η (h (O.ι l')) := fun f g => by
      rw [Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l' _ => by ring
    let c : Option (Fin O.t' × Fin O.t') → Y.Kj := fun o => Option.elim o 1
      (fun q => -(⟨O.B s q.1, O.hB s q.1⟩ * O.A q.1 q.2))
    let hh : Option (Fin O.t' × Fin O.t') → Y.S.M := fun o => Option.elim o (h s) (fun q => h (O.ι q.2))
    have h0 : ∑ o, (c o : P) * η (hh o) = 0 := by
      rw [Fintype.sum_option]
      simp only [c, hh, Option.elim, Subfield.coe_one, one_mul, Subfield.coe_neg, Subfield.coe_mul]
      rw [hsplit (fun l => O.B s l) (fun l l' => (O.A l l' : P))]
      simp only [← O.hb]
      rw [← O.hBe s, add_neg_cancel]
    have h1 := norm_sum_apply_mul_of_isIsometricExtensionOfDeck hd c hh
    rw [h0, norm_zero, norm_eq_zero, Fintype.sum_option] at h1
    simp only [c, hh, Option.elim, map_one, Subfield.coe_one, one_mul, map_neg, map_mul, Subfield.coe_neg,
      Subfield.coe_mul] at h1
    rw [hsplit (fun l => (d ⟨O.B s l, O.hB s l⟩ : P)) (fun l l' => (d (O.A l l') : P)), ← sub_eq_add_neg,
      sub_eq_zero] at h1
    exact h1
end
end Desingularization.LogResolution.AnalyticFrames.FiberAtZero
