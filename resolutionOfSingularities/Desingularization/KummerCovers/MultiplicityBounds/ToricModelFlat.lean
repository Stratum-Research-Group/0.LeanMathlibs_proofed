import Desingularization.KummerCovers.ToricChart

open AlgebraicGeometry CategoryTheory

universe u
namespace Desingularization.SemistableModelConstruction.ToricModels.KummerCovers

section

variable {R M : Type*} [CommRing R] [IsDomain R] [AddCommMonoid M] [IsCancelAdd M]

theorem mem_span_of_smul_mem (q : M) {ϖ : R} (hϖ : ϖ ≠ 0) (f : AddMonoidAlgebra R M)
    (hf : algebraMap R (AddMonoidAlgebra R M) ϖ * f ∈
      Ideal.span {AddMonoidAlgebra.single q (1 : R) - algebraMap R (AddMonoidAlgebra R M) ϖ}) :
    f ∈ Ideal.span {AddMonoidAlgebra.single q (1 : R) - algebraMap R (AddMonoidAlgebra R M) ϖ} := by
  classical
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.1 hf
  have hsm : ∀ h : AddMonoidAlgebra R M, algebraMap R (AddMonoidAlgebra R M) ϖ * h = ϖ • h :=
    fun h => (Algebra.smul_def ϖ h).symm
  have hdiv : ∀ a, ϖ ∣ g.coeff a := by
    intro a
    have h1 : g * AddMonoidAlgebra.single q (1 : R) = ϖ • (f + g) := by
      rw [← hsm, mul_add, ← hg]; ring
    have h2 := congrArg (fun x : AddMonoidAlgebra R M => x.coeff (a + q)) h1
    simp only [AddMonoidAlgebra.coeff_mul_single_add, mul_one, AddMonoidAlgebra.coeff_smul_apply,
      smul_eq_mul] at h2
    exact ⟨_, h2⟩
  let d : R → R := fun c => if hc : ϖ ∣ c then Classical.choose hc else 0
  have hd : ∀ c, ϖ ∣ c → c = ϖ * d c := fun c hc => by
    simp only [d, dif_pos hc]; exact Classical.choose_spec hc
  have hd0 : d 0 = 0 := by
    have := hd 0 (dvd_zero ϖ)
    exact (mul_eq_zero.1 this.symm).resolve_left hϖ
  let g' : AddMonoidAlgebra R M := AddMonoidAlgebra.ofCoeff (Finsupp.mapRange d hd0 g.coeff)
  have hg' : g = ϖ • g' := by
    ext a
    simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, g', Finsupp.mapRange_apply]
    exact hd _ (hdiv a)
  have hreg : ∀ h : AddMonoidAlgebra R M, ϖ • h = 0 → h = 0 := by
    intro h hh
    ext a
    have := congrArg (fun x : AddMonoidAlgebra R M => x.coeff a) hh
    simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul] at this
    simpa using (mul_eq_zero.1 this).resolve_left hϖ
  refine Ideal.mem_span_singleton'.2 ⟨g', ?_⟩
  have h3 : ϖ • (g' * (AddMonoidAlgebra.single q (1 : R) - algebraMap R (AddMonoidAlgebra R M) ϖ) - f) = 0 := by
    rw [smul_sub, ← hsm, ← hsm, ← hg, hg', ← hsm]; ring
  exact sub_eq_zero.1 (hreg _ h3)

theorem torsion_quot_eq_bot [IsDiscreteValuationRing R] (q : M) {ϖ : R} (hϖ : Irreducible ϖ) :
    Submodule.torsion R (AddMonoidAlgebra R M ⧸
      Ideal.span {AddMonoidAlgebra.single q (1 : R) - algebraMap R (AddMonoidAlgebra R M) ϖ}) = ⊥ := by
  set I := Ideal.span {AddMonoidAlgebra.single q (1 : R) - algebraMap R (AddMonoidAlgebra R M) ϖ}
  have h1 : ∀ x : AddMonoidAlgebra R M ⧸ I, ϖ • x = 0 → x = 0 := by
    intro x hx
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Algebra.smul_def, ← Ideal.Quotient.mk_algebraMap, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hx
    exact Ideal.Quotient.eq_zero_iff_mem.2 (mem_span_of_smul_mem q hϖ.ne_zero f hx)
  have h2 : ∀ (j : ℕ) (x : AddMonoidAlgebra R M ⧸ I), ϖ ^ j • x = 0 → x = 0 := by
    intro j
    induction j with
    | zero => intro x hx; simpa using hx
    | succ j ih => intro x hx; rw [pow_succ, mul_smul] at hx; exact h1 x (ih _ hx)
  rw [eq_bot_iff]
  rintro x ⟨⟨a, ha⟩, hax⟩
  have ha0 : a ≠ 0 := nonZeroDivisors.ne_zero ha
  obtain ⟨n, v, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha0 hϖ
  change ((v : R) * ϖ ^ n) • x = 0 at hax
  rw [mul_smul] at hax
  have : ϖ ^ n • x = 0 := by
    have := congrArg (fun y => ((v⁻¹ : Rˣ) : R) • y) hax
    simpa [smul_smul] using this
  exact (Submodule.mem_bot R).2 (h2 n x this)

theorem flat_quotient_single_sub_uniformizer [IsDiscreteValuationRing R] (q : M) {ϖ : R} (hϖ : Irreducible ϖ) :
    Module.Flat R (AddMonoidAlgebra R M ⧸
      Ideal.span {AddMonoidAlgebra.single q (1 : R) - algebraMap R (AddMonoidAlgebra R M) ϖ}) :=
  (Module.Flat.flat_iff_torsion_eq_bot_of_isBezout (R := R)).2 (torsion_quot_eq_bot q hϖ)

theorem flat_toricModel {O' : Type u} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] {n : ℕ}
    (Q : AddSubmonoid (Fin n → ℤ)) (q₀ : Q) (s : ℕ) {ϖ : O'} (hϖ : Irreducible ϖ) :
    Module.Flat O' (ToricModel O' Q q₀ s ϖ) := by
  have := Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.flat_quotient_single_sub_uniformizer (R := O') (M := Q) q₀ hϖ
  exact Module.Flat.trans O' (AddMonoidAlgebra O' Q ⧸
      Ideal.span {AddMonoidAlgebra.single q₀ (1 : O') - algebraMap O' (AddMonoidAlgebra O' Q) ϖ}) _

end

theorem toricModel_flat : FlatOfLocallyToric.{u} := by
  intro O' _ _ _ V g hT
  have : IsZariskiLocalAtSource @Flat.{u} := HasRingHomProperty.instIsZariskiLocalAtSource
  choose U n k s nr q₀ hq ϖ h hv _ hirr het hcomm using hT
  refine IsZariskiLocalAtSource.of_iSup_eq_top (P := @Flat) U
    (eq_top_iff.2 fun v _ => TopologicalSpace.Opens.mem_iSup.2 ⟨v, hv v⟩) fun v => ?_
  rw [← hcomm v]
  have := het v
  have : Flat (Spec.map (CommRingCat.ofHom (algebraMap O'
      (ToricModel O' (monomialCone (nr v)) ⟨q₀ v, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one (hq v)⟩ (s v) (ϖ v))))) := by
    rw [Flat.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.flat_algebraMap_iff]
    exact Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.flat_toricModel _ _ _ (hirr v)
  infer_instance

end Desingularization.SemistableModelConstruction.ToricModels.KummerCovers
