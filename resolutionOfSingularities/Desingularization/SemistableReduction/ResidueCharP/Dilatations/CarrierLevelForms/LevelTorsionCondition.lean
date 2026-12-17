import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.LevelModelInvariance
noncomputable section
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.LevelIdeals
variable {kk : Type u} [Field kk]

section
variable {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)

private theorem isUnit_prod_one_add_X_pow {N : ℕ} {F : Type u} [Field F] (n : Fin N → ℕ) : IsUnit (∏ i, (1 + X i : MvPowerSeries (Fin N) F) ^ n i) :=
  Finset.prod_induction _ IsUnit (fun _ _ ha hb => ha.mul hb) isUnit_one fun i _ =>
    (MvPowerSeries.isUnit_iff_constantCoeff.2 (by simp)).pow _

private theorem map_prod_one_add_X_pow {N : ℕ} (n : Fin N → ℕ) :
    MvPowerSeries.map L.incl (∏ i, (1 + X i : MvPowerSeries (Fin N) L.FormField) ^ n i) = ∏ i, (1 + X i : MvPowerSeries (Fin N) K) ^ n i := by
  simp [map_prod, map_pow, map_add, map_one, MvPowerSeries.map_X]

private theorem isUnit_of_constantCoeff_ne_zero {N : ℕ} {F : Type u} [Field F] {φ : MvPowerSeries (Fin N) F} (h : constantCoeff φ ≠ 0) : IsUnit φ :=
  MvPowerSeries.isUnit_iff_constantCoeff.2 (isUnit_iff_ne_zero.2 h)

theorem map_inclusion_torusExpansion_eq {j : ℕ} (Gk : TorusGrading g.vE K j) (G : TorusGrading L.valuation L.FormField j) (hG : ∀ l x, x ∈ G.pc l ↔ L.incl x ∈ Gk.pc l)
    (τ : L.FormField →ₐ[L.E] MvPowerSeries (Fin j) L.FormField) (τ' : K →ₐ[g.Eb] MvPowerSeries (Fin j) K)
    (id0 : ∀ f, constantCoeff (τ' f) = f)
    (e1 : ∀ l : Fin j → ℤ, ∀ f ∈ Gk.pc l, τ' f * ∏ i, (1 + X i) ^ (-l i).toNat = C f * ∏ i, (1 + X i) ^ (l i).toNat)
    (e2 : ∀ l : Fin j → ℤ, ∀ f ∈ G.pc l, τ f * ∏ i, (1 + X i) ^ (-l i).toNat = C f * ∏ i, (1 + X i) ^ (l i).toNat) :
    ∀ x : L.FormField, MvPowerSeries.map L.incl (τ x) = τ' (L.incl x) := by
  have hhom : ∀ l, ∀ x ∈ G.pc l, MvPowerSeries.map L.incl (τ x) = τ' (L.incl x) := by
    intro l x hx
    have h1 := e1 l _ ((hG l x).1 hx)
    have h2 := congrArg (MvPowerSeries.map L.incl) (e2 l x hx)
    rw [map_mul, map_mul, map_prod_one_add_X_pow, map_prod_one_add_X_pow, MvPowerSeries.map_C] at h2
    exact (isUnit_prod_one_add_X_pow (F := K) _).mul_left_inj.1 (h2.trans h1.symm)
  have hsup : ∀ x ∈ ⨆ l, G.pc l, MvPowerSeries.map L.incl (τ x) = τ' (L.incl x) := by
    intro x hx
    refine Submodule.iSup_induction _ (motive := fun x => MvPowerSeries.map L.incl (τ x) = τ' (L.incl x)) hx
      (fun l x hx => hhom l x hx) (by simp) (fun x y hx hy => ?_)
    rw [map_add, map_add, map_add, hx, hy, map_add]
  intro x
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := G.frac x
  have hu : IsUnit (τ' (L.incl b)) := isUnit_of_constantCoeff_ne_zero (by rw [id0]; exact (map_ne_zero L.incl).2 hb0)
  have e : a / b * b = a := div_mul_cancel₀ a hb0
  have hx : MvPowerSeries.map L.incl (τ (a / b)) * τ' (L.incl b) = τ' (L.incl (a / b)) * τ' (L.incl b) := by
    rw [← hsup b hb, ← map_mul, ← map_mul τ, e, hsup a ha, hsup b hb, ← map_mul τ', ← map_mul L.incl, e]
  exact hu.mul_left_inj.1 hx

theorem inclusion_coeff_torusExpansion_eq_of_numVars_eq {j N N' : ℕ} (Gk : TorusGrading g.vE K j) (G : TorusGrading L.valuation L.FormField j) (hG : ∀ l x, x ∈ G.pc l ↔ L.incl x ∈ Gk.pc l)
    (τ : L.FormField →ₐ[L.E] MvPowerSeries (Fin N) L.FormField) (τ' : K →ₐ[g.Eb] MvPowerSeries (Fin N') K) (id0 : ∀ f, constantCoeff (τ' f) = f)
    (h1 : N' = j) (e1 : ∀ l : Fin j → ℤ, ∀ f ∈ Gk.pc l, τ' f * ∏ i, (1 + X i) ^ (-l (Fin.cast h1 i)).toNat = C f * ∏ i, (1 + X i) ^ (l (Fin.cast h1 i)).toNat)
    (h2 : N = j) (e2 : ∀ l : Fin j → ℤ, ∀ f ∈ G.pc l, τ f * ∏ i, (1 + X i) ^ (-l (Fin.cast h2 i)).toNat = C f * ∏ i, (1 + X i) ^ (l (Fin.cast h2 i)).toNat) :
    ∀ (x : L.FormField) (d : Fin N →₀ ℕ), L.incl (coeff d (τ x)) = coeff (d.mapDomain (Fin.cast (h2.trans h1.symm))) (τ' (L.incl x)) := by
  subst h1
  subst h2
  intro x d
  simp only [Fin.cast_eq_self] at e1 e2
  have hag := map_inclusion_torusExpansion_eq L Gk G hG τ τ' id0 e1 e2 x
  rw [Fin.cast_refl, Finsupp.mapDomain_id, ← hag, MvPowerSeries.coeff_map]

theorem inclusion_coeff_torusPresentation_eq {j : ℕ} (Gk : TorusGrading g.vE K j) (G : TorusGrading L.valuation L.FormField j) (hG : ∀ l x, x ∈ G.pc l ↔ L.incl x ∈ Gk.pc l)
    (tor : LocalPresentation g.vE K) (htor : IsTorusPresentation Gk tor) (p : LocalPresentation L.valuation L.FormField) (hp : IsTorusPresentation G p) :
    ∃ e : p.N = tor.N, ∀ (x : L.FormField) (d : Fin p.N →₀ ℕ), L.incl (coeff d (p.τ x)) = coeff (d.mapDomain (Fin.cast e)) (tor.τ (L.incl x)) := by
  obtain ⟨-, -, h1, e1⟩ := htor
  obtain ⟨-, -, h2, e2⟩ := hp
  exact ⟨_, inclusion_coeff_torusExpansion_eq_of_numVars_eq L Gk G hG p.τ tor.τ tor.id0 h1 e1 h2 e2⟩
end

theorem levelTorsionCondition_of_forall_torsion (g : RankOneBase kk) (hTL : ∀ L : DiscreteSubfield g, Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties L.valuation) : LevelTorusPresentationExists g := by
  intro A L G hG
  have hEssFiniteType : Algebra.EssFiniteType L.E L.FormField := IntermediateField.fg_top_iff.1 L.fg
  obtain ⟨p, hp⟩ := (hTL L.toDiscreteSubfieldOver).ex G hEssFiniteType
  refine ⟨p, hp, fun I hI f hf d => ?_⟩
  obtain ⟨e, he⟩ := inclusion_coeff_torusPresentation_eq L A.F.G G hG A.c.tor A.c.isTor p hp
  obtain ⟨c, hc, hce⟩ := hI f hf (d.mapDomain (Fin.cast e))
  have : coeff d (p.τ f) = c := L.incl.injective ((he f d).trans hce.symm)
  rw [this]; exact hc

end Desingularization.SemistableReduction.LevelIdeals
