import Foliation.AllRanks.Local.GoodLocus.DivisorialAffineModel

universe u

namespace Foliation.AllRanks.Local.GoodLocus

open IsLocalRing GoodLocus Statement.CompleteModels

def RegularClosedPointOnModelExists : Prop :=
  ∀ (k L : Type u) [Field k] [CharZero k] [IsAlgClosed k] [Field L] [Algebra k L]
    (μ : AddValuation L (WithTop ℤ)) (A : Subalgebra k L), A.FG →
    (∀ z : L, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ z = a / b) →
    (∀ a ∈ A, 0 ≤ μ a) → (∀ f : L, 0 ≤ μ f → ∃ a ∈ A, ∃ b ∈ A, μ b = 0 ∧ f = a / b) →
    ∀ s : A, μ (s : L) = ((1 : ℤ) : WithTop ℤ) → ∀ F : A, μ (F : L) = 0 →
    (∀ D : Ideal A, D.IsMaximal → (∀ a : A, 0 < μ (a : L) → a ∈ D) → ∃ a ∈ D, μ (a : L) = 0) →
    ∃ (D : Ideal A) (_ : D.IsMaximal) (O : Subalgebra k L) (_ : (O : Set L) = localizationSet k A D)
      (_ : IsRegularLocalRing O) (m : ℕ) (x : Fin (m + 1 + 1) → O),
      Ideal.span (Set.range x) = maximalIdeal O ∧ ringKrullDim O = (m + 1 + 1 : ℕ) ∧ (x 0 : L) = s ∧
      (∀ a : A, IsNonunitIn (O : Set L) (a : L) ↔ a ∈ D) ∧ F ∉ D ∧ (∀ a : A, 0 < μ (a : L) → a ∈ D)

theorem isMaximal_comap_of_fg_subalgebra {k L B : Type*} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [CommRing B] [Algebra k B]
    [Algebra B L] [IsScalarTower k B L] (A : Subalgebra k L) (hA : A.FG) (φ : B →+* A)
    (hφ : ∀ b, (φ b : L) = algebraMap B L b) (D : Ideal A) [hD : D.IsMaximal] : (D.comap φ).IsMaximal := by
  have : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).mp hA
  have : Algebra.FiniteType k (A ⧸ D) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k D) (Ideal.Quotient.mkₐ_surjective k D)
  let _ : Field (A ⧸ D) := Ideal.Quotient.field D
  have : Module.Finite k (A ⧸ D) := finite_of_finite_type_of_isJacobsonRing k (A ⧸ D)
  have : Algebra.IsIntegral k (A ⧸ D) := Algebra.IsIntegral.of_finite k _
  have hsurj : Function.Surjective (algebraMap k (A ⧸ D)) := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k)).2
  let ψ : B →+* A ⧸ D := (Ideal.Quotient.mk D).comp φ
  have hψ : Function.Surjective ψ := by
    intro y
    obtain ⟨c, rfl⟩ := hsurj y
    refine ⟨algebraMap k B c, ?_⟩
    show Ideal.Quotient.mk D (φ _) = algebraMap k (A ⧸ D) c
    rw [← Ideal.Quotient.mk_algebraMap]
    congr 1
    apply Subtype.ext
    rw [hφ, ← IsScalarTower.algebraMap_apply]
    rfl
  have hker : RingHom.ker ψ = D.comap φ := by
    ext b
    simp [ψ, Ideal.Quotient.eq_zero_iff_mem]
  rw [← hker]
  exact RingHom.ker_isMaximal_of_surjective ψ hψ

theorem logRegularModelPointExists_of_regularClosedPointOnModelExists (hPt : RegularClosedPointOnModelExists.{u}) : LogRegularModelPointExists.{u} := by
  intro k _ _ _ B _ _ _ _ L _ _ _ _ _ Q _ hQmax μ hdiv hcen θ hθ s hs r v hv h hh
  classical
  obtain ⟨sB, hsB⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra k B).FG)
  have hs0 : s ≠ 0 := by
    intro h0; rw [h0, AddValuation.map_zero] at hs; exact WithTop.top_ne_coe hs
  set w : L := θ s / s with hwdef
  have hw0 : 0 ≤ μ w := by
    have h1 := hθ s
    rw [hs] at h1
    by_cases h0 : θ s = 0
    · rw [hwdef, h0, zero_div, AddValuation.map_zero]; exact le_top
    · have hne : μ (θ s) ≠ ⊤ := by rw [Ne, AddValuation.top_iff]; exact h0
      obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.1 hne
      rw [← hz] at h1
      have hz1 : (1 : ℤ) ≤ z := by exact_mod_cast h1
      rw [hwdef, div_eq_mul_inv, AddValuation.map_mul, AddValuation.map_inv, hs, ← hz,
        ← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_add]
      exact_mod_cast (show (0 : ℤ) ≤ z + -1 by omega)
  let S : Finset L := sB.image (algebraMap B L) ∪ {s, w} ∪ Finset.univ.image v ∪ Finset.univ.image (fun i => (v i)⁻¹)
  have hS : ∀ z ∈ S, 0 ≤ μ z := by
    intro z hz
    simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ,
      true_and] at hz
    rcases hz with ((⟨b, -, rfl⟩ | rfl | rfl) | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · exact (hcen b).1
    · rw [hs]; exact_mod_cast (show (0 : ℤ) ≤ 1 by norm_num)
    · exact hw0
    · rw [hv i]
    · rw [AddValuation.map_inv, hv i]; simp
  obtain ⟨A2, hfg, hSA, hA2O, hθA, hfrac, hloc⟩ := thetaStableAffineModelExists k L μ hdiv S hS θ hθ
  have hBA : ∀ b : B, algebraMap B L b ∈ A2 := by
    have : (⊤ : Subalgebra k B) ≤ A2.comap (IsScalarTower.toAlgHom k B L) := by
      rw [← hsB, Algebra.adjoin_le_iff]
      intro b hb
      exact hSA _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_coe.1 hb)))))
    exact fun b => this trivial
  let φ : B →+* A2 := (algebraMap B L).codRestrict A2 hBA
  have hφ : ∀ b, (φ b : L) = algebraMap B L b := fun b => rfl
  have hsA : s ∈ A2 := hSA _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_insert_self _ _))))
  have hwA : w ∈ A2 := hSA _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))
  have hvA : ∀ i, v i ∈ A2 := fun i => hSA _ (Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  have hviA : ∀ i, (v i)⁻¹ ∈ A2 := fun i => hSA _ (Finset.mem_union_right _
    (Finset.mem_image_of_mem (fun i => (v i)⁻¹) (Finset.mem_univ i)))
  have hμh : μ (algebraMap B L h) = 0 := by
    have h1 := (hcen h).1
    have h2 : ¬ 0 < μ (algebraMap B L h) := fun h' => hh ((hcen h).2.1 h')
    exact le_antisymm (not_lt.1 h2) h1
  have hnm : ∀ D : Ideal A2, D.IsMaximal → (∀ a : A2, 0 < μ (a : L) → a ∈ D) → ∃ a ∈ D, μ (a : L) = 0 := by
    intro D hD hPD
    by_contra hcon
    push Not at hcon
    have hDpos : ∀ a ∈ D, 0 < μ (a : L) := fun a ha =>
      lt_of_le_of_ne (hA2O _ a.2) (fun h0 => hcon a ha h0.symm)
    have hmax := isMaximal_comap_of_fg_subalgebra A2 hfg φ hφ D
    have hQeq : D.comap φ = Q := by
      ext b
      rw [Ideal.mem_comap]
      constructor
      · intro hb; exact (hcen b).2.1 (hDpos _ hb)
      · intro hb; exact hPD _ ((hcen b).2.2 hb)
    exact hQmax (hQeq ▸ hmax)
  obtain ⟨D, hD, O, hO, hreg, m, x, hspan, hdim, hx0, hnu, hFD, hP2D⟩ :=
    hPt k L μ A2 hfg hfrac hA2O hloc ⟨s, hsA⟩ hs ⟨algebraMap B L h, hBA h⟩ hμh hnm
  have h1D : (1 : A2) ∉ D := fun h1 => hD.ne_top ((Ideal.eq_top_iff_one _).2 h1)
  have hA2O' : ∀ a ∈ A2, a ∈ O := by
    intro a ha
    have : a ∈ (O : Set L) := by
      rw [hO]; exact ⟨⟨a, ha⟩, 1, h1D, by simp⟩
    exact this
  refine ⟨A2, hfg, hfrac, D, hD, O, hO, hreg, m, x, hspan, hdim, hx0, ?_, ?_, ?_, ?_⟩
  · intro z hz
    have hz' : z ∈ (O : Set L) := hz
    rw [hO] at hz'
    obtain ⟨a, b, hbD, rfl⟩ := hz'
    have hb0 : (b : L) ≠ 0 := by
      intro h0; exact hbD ((Subtype.ext h0 : b = 0) ▸ D.zero_mem)
    have hb2 : b ^ 2 ∉ D := fun h2 => hbD (hD.isPrime.mem_of_pow_mem 2 h2)
    have hnum : (b : L) * θ a - (a : L) * θ b ∈ A2 :=
      sub_mem (mul_mem b.2 (hθA _ a.2)) (mul_mem a.2 (hθA _ b.2))
    have : θ ((a : L) / (b : L)) ∈ (O : Set L) := by
      rw [hO]
      refine ⟨⟨_, hnum⟩, b ^ 2, hb2, ?_⟩
      rw [Derivation.leibniz_div]
      simp only [smul_eq_mul, SubmonoidClass.coe_pow]
      field_simp
    exact this
  · exact ⟨w, hA2O' w hwA, by rw [hwdef]; field_simp⟩
  · exact fun i => ⟨hA2O' _ (hvA i), hA2O' _ (hviA i)⟩
  · refine ⟨D.comap φ, isMaximal_comap_of_fg_subalgebra A2 hfg φ hφ D, ?_, ?_, ?_⟩
    · intro b hb
      rw [Ideal.mem_comap]
      exact hP2D _ ((hcen b).2.2 hb)
    · intro hmem
      rw [Ideal.mem_comap] at hmem
      exact hFD hmem
    · intro b
      refine ⟨hA2O' _ (hBA b), ?_⟩
      rw [Ideal.mem_comap]
      exact hnu (φ b)

end Foliation.AllRanks.Local.GoodLocus

namespace Foliation.AllRanks.Local.GoodLocus

open GoodLocus

theorem preservingDerivationsInValuationSpan_of_isStronglyGood_of_regularClosedPointOnModelExists (h3 : StronglyGoodImpliesValuationSpan.{u}) (h8a : StronglyGoodLocusOpen.{u}) (hPt : RegularClosedPointOnModelExists.{u}) : ValuationSpanOnStronglyGoodLocus.{u} :=
  preservingDerivationsInValuationSpan_of_isStronglyGood_of_logRegularModelPointExists h3 h8a (logRegularModelPointExists_of_regularClosedPointOnModelExists hPt)

theorem preservingDerivationsInValuationSpan_iff_isStronglyGood_of_regularClosedPointOnModelExists (h3 : StronglyGoodImpliesValuationSpan.{u}) (h4 : ValuationSpanImpliesStronglyGood.{u}) (h8a : StronglyGoodLocusOpen.{u}) (hPt : RegularClosedPointOnModelExists.{u}) :
    ValuationSpanIffStronglyGoodAtClosedPoints.{u} :=
  preservingDerivationsInValuationSpan_iff_isStronglyGood_of_logRegularModelPointExists h3 h4 h8a (logRegularModelPointExists_of_regularClosedPointOnModelExists hPt)

end Foliation.AllRanks.Local.GoodLocus
