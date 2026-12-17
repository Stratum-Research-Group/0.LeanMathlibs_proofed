import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.HomogeneousGenerator
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LogBlowupUnitLocus
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Slices Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.StrictNormalCrossingsSlice
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem isHomogeneous_mul {j : ℕ} {G : TorusGrading k K j} {a b : K} (ha : IsHomogeneous G a) (hb : IsHomogeneous G b) : IsHomogeneous G (a * b) := by
  obtain ⟨l, hl⟩ := ha
  obtain ⟨l', hl'⟩ := hb
  exact ⟨_, G.mul _ _ _ _ hl hl'⟩

theorem isHomogeneous_inv {j : ℕ} {G : TorusGrading k K j} {a : K} (ha : IsHomogeneous G a) : IsHomogeneous G a⁻¹ := by
  obtain ⟨l, hl⟩ := ha
  exact ⟨_, G.inv _ _ hl⟩

theorem isHomogeneous_div {j : ℕ} {G : TorusGrading k K j} {a b : K} (ha : IsHomogeneous G a) (hb : IsHomogeneous G b) : IsHomogeneous G (a / b) := by
  rw [div_eq_mul_inv]
  exact isHomogeneous_mul ha (isHomogeneous_inv hb)

theorem isHomogeneous_pow {j : ℕ} {G : TorusGrading k K j} {a : K} (ha : IsHomogeneous G a) (n : ℕ) : IsHomogeneous G (a ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact ⟨0, G.one⟩
  | succ n ih => rw [pow_succ]; exact isHomogeneous_mul ih ha

theorem isHomogeneous_bot {j : ℕ} (G : TorusGrading k K j) : G.IsHomogeneous (⊥ : Subalgebra k K) := by
  intro x hx
  rw [Subalgebra.mem_toSubmodule, Algebra.mem_bot] at hx
  obtain ⟨c, rfl⟩ := hx
  have h0 : algebraMap k K c ∈ G.pc 0 ⊓ Subalgebra.toSubmodule (⊥ : Subalgebra k K) :=
    ⟨by rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ c G.one,
      Subalgebra.algebraMap_mem _ c⟩
  exact Submodule.mem_iSup_of_mem 0 h0

theorem isHomogeneous_adjoin_and_fg_of_finite [FaithfulSMul k K] (hG : GradingProperties k) {j : ℕ} {G : TorusGrading k K j} {E : Set K} (hE : E.Finite)
    (hh : ∀ f ∈ E, IsHomogeneous G f) : G.IsHomogeneous (Algebra.adjoin k E) ∧ (Algebra.adjoin k E).FG := by
  have h1 := hG.adjoin (isHomogeneous_bot G) hh
  have e : Algebra.adjoin k (((⊥ : Subalgebra k K) : Set K) ∪ E) = Algebra.adjoin k E := by
    apply le_antisymm
    · rw [Algebra.adjoin_le_iff]
      exact Set.union_subset (fun x hx => (bot_le : (⊥ : Subalgebra k K) ≤ Algebra.adjoin k E) hx)
        Algebra.subset_adjoin
    · exact Algebra.adjoin_mono Set.subset_union_right
  rw [e] at h1
  exact ⟨h1, ⟨hE.toFinset, by rw [Set.Finite.coe_toFinset]⟩⟩

end

variable (k : Type u) [CommRing k]

theorem unitLocusIsHomogeneousOpen_of_modelProperties (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hG : GradingProperties k) (hV : VarietyProperties k) (hM : ModelProperties k) : UnitLocusIsHomogeneousOpen k := by
  intro K K' _ _ _ _ _ _ _ _ j F c₀ μ F' m Ξ₁ _ hcube
  obtain ⟨-, -, -, -, -, hup, hμ⟩ := hcube
  have hloc : ∀ R ∈ Ξ₁.V, IsLocalSubalgebra R := fun R hR => by
    obtain ⟨J, -, e⟩ := Ξ₁.model
    have h := Ξ₁.op.1 hR
    rw [e] at h
    exact isLocalSubalgebra_of_mem_normalizedBlowup hB h
  have hXX : F.IsBlowupModel F.X := (hM.self F).1
  have hXo : IsOpenSubspace F.X F.X := ⟨subset_rfl, fun R hR => hV.pt F.var hR⟩
  have hNi : F.G.IsHomogeneousIdeal F.X (idealPow m.num.J m.den.D) := ((hM.qops hXX hXo m.num.q m.num.q).2.2.1 m.den.D).2.1
  have hDi : F.G.IsHomogeneousIdeal F.X (idealPow m.den.J m.num.D) := ((hM.qops hXX hXo m.den.q m.den.q).2.2.1 m.num.D).2.1
  have hupH : ∀ x : K, IsHomogeneous F.G x → IsHomogeneous F'.G (algebraMap K K' x) := fun x ⟨l, hl⟩ => ⟨_, hup l x hl⟩
  have key : ∀ R0 ∈ unitLocus F Ξ₁.V m μ, ∃ B2, IsNormalAffineChart B2 ∧ F'.G.IsHomogeneous B2 ∧ R0 ∈ spec B2 ∧
      spec B2 ⊆ unitLocus F Ξ₁.V m μ := by
    intro R0 hR0
    obtain ⟨hR0V, a, b, ha, hb, hu⟩ := hR0
    have hl0 := hloc R0 hR0V
    have ha0 : a ≠ 0 := by rintro rfl; apply hu.2.1; simp
    have hb0 : b ≠ 0 := by rintro rfl; apply hu.2.1; simp
    obtain ⟨A₁, S, s, hA₁c, hA₁i, hA₁X, hA₁R, hSf, hSh, hSg, hs, hs0, hsu, hsm⟩ :=
      exists_homogeneous_generator_of_pullToExtension_eq hB hV _ hNi hl0 ha0 ha
    obtain ⟨A₂, S₂, s₂, hA₂c, hA₂i, hA₂X, hA₂R, hS₂f, hS₂h, hS₂g, hs₂, hs₂0, hs₂u, hs₂m⟩ :=
      exists_homogeneous_generator_of_pullToExtension_eq hB hV _ hDi hl0 hb0 hb
    have hsU : algebraMap K K' s ≠ 0 := (map_ne_zero _).2 hs0
    have hs₂U : algebraMap K K' s₂ ≠ 0 := (map_ne_zero _).2 hs₂0
    have hu'U : IsUnitIn R0 (μ ^ (m.num.D * m.den.D) * algebraMap K K' s₂ / algebraMap K K' s) := by
      have e : μ ^ (m.num.D * m.den.D) * algebraMap K K' s₂ / algebraMap K K' s =
          (algebraMap K K' s₂ / b) * (algebraMap K K' s / a)⁻¹ * (μ ^ (m.num.D * m.den.D) * b / a) := by
        field_simp
      rw [e]
      exact isUnitIn_mul (isUnitIn_mul hs₂u (isUnitIn_inv hsu)) hu
    obtain ⟨T₁, hT₁f, hT₁h, hT₁e⟩ := hG.gens hA₁i hA₁c.1
    obtain ⟨T₂, hT₂f, hT₂h, hT₂e⟩ := hG.gens hA₂i hA₂c.1
    set u' := μ ^ (m.num.D * m.den.D) * algebraMap K K' s₂ / algebraMap K K' s with hu'
    set E : Set K' := (algebraMap K K' '' T₁) ∪ (algebraMap K K' '' T₂) ∪
      ((fun t => algebraMap K K' t / algebraMap K K' s) '' S) ∪
      ((fun t => algebraMap K K' t / algebraMap K K' s₂) '' S₂) ∪ {u', u'⁻¹} with hE
    have hEf : E.Finite :=
      ((((hT₁f.image _).union (hT₂f.image _)).union (hSf.image _)).union (hS₂f.image _)).union
        (Set.toFinite _)
    have hEh : ∀ f ∈ E, IsHomogeneous F'.G f := by
      rintro x ((((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩) | hx)
      · exact hupH _ (hT₁h t ht)
      · exact hupH _ (hT₂h t ht)
      · exact isHomogeneous_div (hupH _ (hSh t ht)) (hupH _ (hSh s hs))
      · exact isHomogeneous_div (hupH _ (hS₂h t ht)) (hupH _ (hS₂h s₂ hs₂))
      · have h1 : IsHomogeneous F'.G u' :=
          isHomogeneous_div (isHomogeneous_mul (isHomogeneous_pow ⟨_, hμ⟩ _) (hupH _ (hS₂h s₂ hs₂))) (hupH _ (hSh s hs))
        rcases hx with rfl | rfl
        · exact h1
        · exact isHomogeneous_inv h1
    have hER : E ⊆ R0 := by
      rintro x ((((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩) | hx)
      · exact hA₁R (by rw [hT₁e]; exact Algebra.subset_adjoin ht)
      · exact hA₂R (by rw [hT₂e]; exact Algebra.subset_adjoin ht)
      · exact hsm t ht
      · exact hs₂m t ht
      · rcases hx with rfl | rfl
        · exact hu'U.1
        · exact hu'U.2.2
    obtain ⟨hBxi, hBxfg⟩ := isHomogeneous_adjoin_and_fg_of_finite hG hEf hEh
    obtain ⟨B, hBc, hBi, hR0B, hBV⟩ := Ξ₁.inv R0 hR0V
    obtain ⟨f, hfB, hfh, hfU, hBxle⟩ := hG.spread hBi hBxi hBxfg hR0B (Algebra.adjoin_le hER)
    have hf0 : f ≠ 0 := hfU.2.1
    obtain ⟨hc, hspec⟩ := hB.away_chart hBc hfB hf0
    refine ⟨away B f, hc, ?_, ?_, ?_⟩
    · obtain ⟨l, hl⟩ := hfh
      exact hG.adjoin hBi (S := {f⁻¹}) (by rintro g rfl; exact ⟨-l, F'.G.inv _ _ hl⟩)
    · rw [hspec]
      exact ⟨hR0B, hfU⟩
    · intro R hR
      have hR' := hR
      rw [hspec] at hR'
      obtain ⟨hRB, -⟩ := hR'
      have hlR : IsLocalSubalgebra R := (hB.spec_iff.1 hRB).1
      have hBfR : away B f ≤ R := (hB.spec_iff.1 hR).2.1
      have hER' : E ⊆ R := fun x hx => hBfR (hBxle (Algebra.subset_adjoin hx))
      have hA₁R' : A₁ ≤ comapBase (K := K) R := by
        rw [hT₁e]
        exact Algebra.adjoin_le (fun t ht => hER' (Or.inl (Or.inl (Or.inl (Or.inl ⟨t, ht, rfl⟩)))))
      have hA₂R' : A₂ ≤ comapBase (K := K) R := by
        rw [hT₂e]
        exact Algebra.adjoin_le (fun t ht => hER' (Or.inl (Or.inl (Or.inl (Or.inr ⟨t, ht, rfl⟩)))))
      refine ⟨hBV hRB, algebraMap K K' s, algebraMap K K' s₂,
        pullToExtension_eq_spanIn_singleton_of_div_mem hB hV F.var _ hA₁X hSg hs hlR hA₁R'
          (fun t ht => hER' (Or.inl (Or.inl (Or.inr ⟨t, ht, rfl⟩)))) hs0,
        pullToExtension_eq_spanIn_singleton_of_div_mem hB hV F.var _ hA₂X hS₂g hs₂ hlR hA₂R'
          (fun t ht => hER' (Or.inl (Or.inr ⟨t, ht, rfl⟩))) hs₂0, ?_⟩
      exact ⟨hER' (Or.inr (Or.inl rfl)), hu'U.2.1, hER' (Or.inr (Or.inr rfl))⟩
  refine ⟨⟨fun R hR => hR.1, fun R hR => ?_⟩, fun R hR => key R hR⟩
  obtain ⟨B2, h1, -, h3, h4⟩ := key R hR
  exact ⟨B2, h1, h3, h4⟩

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LogBlowupUnitLocus
