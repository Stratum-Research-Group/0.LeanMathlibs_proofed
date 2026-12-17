import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.DerivationOver
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.DerivationVanishingOnGenerators
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CotangentSpaceDerivations
open MvPowerSeries IsLocalRing
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GoodnessDescendsFromGenericTranslate
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

section
variable {σ : Type} [DecidableEq σ] {τ : PowerSeriesHom k K σ} {z : Subalgebra k K} [IsLocalRing z]

theorem isDerivationOver_derivCoeffSeries (hk : Preserves τ z) {D : z → ResidueField z} (hD : IsDerivationOver (residue z) D) :
    IsDerivationOver (residueCoeffAlgHom (σ := σ) hk).toRingHom (derivCoeffSeries (σ := σ) hk D) := by
  refine ⟨fun a b => ?_, fun a b => ?_⟩
  · ext d; simp only [coeff_derivCoeffSeries, map_add, coeffSubalg_add, hD.add]
  · ext d
    have hsum : ∀ {ι : Type} (s : Finset ι) (f : ι → z), D (∑ i ∈ s, f i) = ∑ i ∈ s, D (f i) := by
      intro ι s f
      classical
      induction s using Finset.induction_on with
      | empty => simp [hD.map_zero]
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hD.add, ih]
    rw [coeff_derivCoeffSeries, coeffSubalg_mul, hsum, map_add, coeff_mul, mul_comm ((residueCoeffAlgHom hk).toRingHom b), coeff_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hD.leib]
    simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, coeff_residueCoeffAlgHom, coeff_derivCoeffSeries]
    ring
end

section
variable {σ : Type} [Finite σ] {τ : PowerSeriesHom k K σ} {z ξ : Subalgebra k K} {π : IdealSheaf k K}

theorem mem_span_of_mem_spanIn {ξ : Subalgebra k K} {T : Set K} (hT : T ⊆ ξ) {g : K} (hg : g ∈ spanIn ξ T) :
    ∀ hgξ : g ∈ ξ, (⟨g, hgξ⟩ : ξ) ∈ Ideal.span {x : ξ | (x : K) ∈ T} := by
  change g ∈ Submodule.span ξ T at hg
  induction hg using Submodule.span_induction with
  | mem x hx => intro h; exact Ideal.subset_span hx
  | zero => intro h; exact (Ideal.span _).zero_mem
  | add x y hx hy ihx ihy =>
    intro h
    have hxξ : x ∈ ξ := spanIn_subset_of_subset hT hx
    have hyξ : y ∈ ξ := spanIn_subset_of_subset hT hy
    have : (⟨x + y, h⟩ : ξ) = ⟨x, hxξ⟩ + ⟨y, hyξ⟩ := rfl
    rw [this]; exact (Ideal.span _).add_mem (ihx hxξ) (ihy hyξ)
  | smul r x hx ihx =>
    intro h
    have hxξ : x ∈ ξ := spanIn_subset_of_subset hT hx
    have : (⟨r • x, h⟩ : ξ) = r * ⟨x, hxξ⟩ := rfl
    rw [this]; exact (Ideal.span _).mul_mem_left r (ihx hxξ)

theorem DescentHypotheses.card_derivations_le_numFreeParams_add_numResidueLifts [Desingularization.LogResolution.FFiniteCharPos k] (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (H : DescentHypotheses τ z ξ π) [IsLocalRing z] (c : LogCoordinates ξ (π ξ))
    (E : Set K) (hEs : ∀ f ∈ E, IsUnitMultiple z τ f) (hEz : E ⊆ nonUnitsIn z)
    (hEξ : ∀ a ∈ c.Q, a ≠ 0 → Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.laurentMonomial c.e a ∈ spanIn ξ E)
    {N : ℕ} (D : Fin N → z → ResidueField z) (hP : ∀ j, IsDerivationOver (residue z) (D j))
    (hkill : ∀ j, ∀ f : z, (f : K) ∈ E → D j f = 0)
    (hind : ∀ a : Fin N → ResidueField z, (∀ f, ∑ j, a j * D j f = 0) → a = 0) :
    N ≤ c.c + c.d := by
  classical
  set p := ringExpChar K with hpdef
  have hpk : 1 < ringExpChar k := Desingularization.LogResolution.FFiniteCharPos.pos
  have hKk : ringExpChar K = ringExpChar k := Desingularization.LogResolution.ringExpChar_eq_of_algebra k K
  haveI hfp : Fact p.Prime := ⟨by rw [hpdef, hKk]; exact (Desingularization.LogResolution.ringExpChar_prime_and_charP_of_one_lt k hpk).1⟩
  haveI : CharP k p := by rw [hpdef, hKk]; exact (Desingularization.LogResolution.ringExpChar_prime_and_charP_of_one_lt k hpk).2
  haveI : CharP z p := charP_of_injective_algebraMap (algebraMap k z).injective p
  haveI : CharP (ResidueField z) p := charP_quotient_of_le_maximalIdeal p (maximalIdeal z) le_rfl
  have : IsDomain (MvPowerSeries σ (ResidueField z)) := NoZeroDivisors.to_isDomain _
  haveI : CharP (MvPowerSeries σ (ResidueField z)) p :=
    charP_of_injective_algebraMap (algebraMap (ResidueField z) (MvPowerSeries σ (ResidueField z))).injective p
  let L := FractionRing (MvPowerSeries σ (ResidueField z))
  have hιinj : Function.Injective (algebraMap (MvPowerSeries σ (ResidueField z)) L) := IsFractionRing.injective _ _
  haveI : CharP L p := charP_of_injective_algebraMap hιinj p
  let ι : MvPowerSeries σ (ResidueField z) →+* L := algebraMap _ L
  let Φ : z →+* L := ι.comp (residueCoeffAlgHom (σ := σ) H.keep).toRingHom
  have hres0 : ∀ x : z, (x : K) ∈ nonUnitsIn z → residue z x = 0 := fun x hx => by
    rw [residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff, ← hB.isU_iff]; exact hx.2
  have hresU : ∀ x : z, IsUnitIn z (x : K) → residue z x ≠ 0 := fun x hx => by
    rw [ne_eq, residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff, not_not, ← hB.isU_iff]; exact hx
  have hΦ : ∀ b : z, IsUnitIn ξ (b : K) → Φ b ≠ 0 := by
    intro b hb h0
    obtain ⟨d, hd⟩ := (H.gen.2 b b.2).mp hb
    have h1 : residueCoeffAlgHom (σ := σ) H.keep b = 0 := hιinj (by rw [map_zero]; exact h0)
    have h2 := congrArg (coeff d) h1
    rw [coeff_residueCoeffAlgHom, map_zero] at h2
    exact hresU (coeffSubalg H.keep b d) hd h2
  have hΦ0 : ∀ b : z, ¬ IsUnitIn ξ (b : K) → Φ b = 0 := by
    intro b hb
    have : residueCoeffAlgHom (σ := σ) H.keep b = 0 := by
      ext d
      rw [coeff_residueCoeffAlgHom, map_zero]
      refine hres0 _ ⟨(coeffSubalg H.keep b d).2, fun hu => hb ((H.gen.2 b b.2).mpr ⟨d, hu⟩)⟩
    simp [Φ, this]
  obtain ⟨Ψ, hΨrep, hext⟩ := exists_ringHom_derivation_extension_of_isLocalizationOf (H.isLocalizationOf hB) Φ hΦ
  let δ : Fin N → z → L := fun j f => ι (derivCoeffSeries H.keep (D j) f)
  have hδ : ∀ j, IsDerivationOver Φ (δ j) := by
    intro j
    have h := isDerivationOver_derivCoeffSeries (σ := σ) H.keep (hP j)
    refine ⟨fun a b => ?_, fun a b => ?_⟩
    · simp only [δ, h.add, map_add]
    · simp only [δ, h.leib, map_add, map_mul]; rfl
  choose Δ hΔ hΔincl using fun j => hext (δ j) (hδ j)
  have hunit1 : IsUnitIn ξ ((1 : z) : K) := ⟨one_mem ξ, one_ne_zero, by simp⟩
  have hΨincl : ∀ f : z, Ψ (Subalgebra.inclusion (H.le_localization hB) f) = Φ f := fun f => by
    rw [hΨrep _ f 1 hunit1 (by simp), map_one, div_one]
  have hΨ0 : ∀ x : ξ, (x : K) ∈ nonUnitsIn ξ → Ψ x = 0 := by
    intro x hx
    obtain ⟨a, ha, b, hb, hbu, hab⟩ := (H.isLocalizationOf hB).2 x x.2
    rw [hΨrep x ⟨a, ha⟩ ⟨b, hb⟩ hbu hab]
    have : ¬ IsUnitIn ξ a := fun hau => hx.2 (by rw [hab]; exact isUnitIn_div hau hbu)
    rw [hΦ0 ⟨a, ha⟩ this, zero_div]
  have hEgen : ∀ e ∈ E, ∃ he : e ∈ z, Φ ⟨e, he⟩ = 0 ∧ ∀ j, δ j ⟨e, he⟩ = 0 := by
    intro e he
    have hez : e ∈ z := (hEz he).1
    obtain ⟨u, hu, -, hτ⟩ := hEs e he
    have hcz : ∀ d, coeffSubalg H.keep ⟨e, hez⟩ d = ⟨e, hez⟩ * ⟨coeff d u, hu d⟩ := fun d => by
      apply Subtype.ext; simp [coeffSubalg, hτ, coeff_C_mul]
    have hre : residue z ⟨e, hez⟩ = 0 := hres0 _ (hEz he)
    refine ⟨hez, ?_, fun j => ?_⟩
    · have : residueCoeffAlgHom (σ := σ) H.keep ⟨e, hez⟩ = 0 := by
        ext d; rw [coeff_residueCoeffAlgHom, hcz, map_mul, hre, zero_mul, map_zero]
      simp [Φ, this]
    · have : derivCoeffSeries (σ := σ) H.keep (D j) ⟨e, hez⟩ = 0 := by
        ext d
        rw [coeff_derivCoeffSeries, hcz, (hP j).leib, map_zero, hre, hkill j ⟨e, hez⟩ he, zero_mul, mul_zero, add_zero]
      simp [δ, this]
  have hspanE : ∀ g ∈ spanIn ξ E, ∀ hg : g ∈ ξ, Ψ ⟨g, hg⟩ = 0 ∧ ∀ j, Δ j ⟨g, hg⟩ = 0 := by
    intro g hg
    change g ∈ Submodule.span ξ E at hg
    induction hg using Submodule.span_induction with
    | mem x hx =>
      intro hxξ
      obtain ⟨hez, h1, h2⟩ := hEgen x hx
      have : (⟨x, hxξ⟩ : ξ) = Subalgebra.inclusion (H.le_localization hB) ⟨x, hez⟩ := rfl
      rw [this, hΨincl]
      exact ⟨h1, fun j => by rw [hΔincl]; exact h2 j⟩
    | zero =>
      intro h0
      have : (⟨0, h0⟩ : ξ) = 0 := rfl
      rw [this, map_zero]; exact ⟨rfl, fun j => (hΔ j).map_zero⟩
    | add x y hx hy ihx ihy =>
      intro hxy
      have hxξ : x ∈ ξ := spanIn_subset_of_subset (fun f hf => (H.le_localization hB) (hEz hf).1) hx
      have hyξ : y ∈ ξ := spanIn_subset_of_subset (fun f hf => (H.le_localization hB) (hEz hf).1) hy
      have : (⟨x + y, hxy⟩ : ξ) = ⟨x, hxξ⟩ + ⟨y, hyξ⟩ := rfl
      rw [this, map_add, (ihx hxξ).1, (ihy hyξ).1, add_zero]
      exact ⟨rfl, fun j => by rw [(hΔ j).add, (ihx hxξ).2 j, (ihy hyξ).2 j, add_zero]⟩
    | smul r x hx ihx =>
      intro hrx
      have hxξ : x ∈ ξ := spanIn_subset_of_subset (fun f hf => (H.le_localization hB) (hEz hf).1) hx
      have : (⟨r • x, hrx⟩ : ξ) = r * ⟨x, hxξ⟩ := rfl
      rw [this, map_mul, (ihx hxξ).1, mul_zero]
      exact ⟨rfl, fun j => by rw [(hΔ j).leib, (ihx hxξ).1, (ihx hxξ).2 j, mul_zero, zero_mul, add_zero]⟩
  have hWξ : ∀ i, c.W i ∈ ξ := fun i => c.res.1 i
  have hyξ : ∀ l, c.y l ∈ ξ := fun l => by
    have : c.y l ∈ nonUnitsIn ξ := by rw [c.maxl]; exact subset_spanIn _ _ (Or.inr ⟨l, rfl⟩)
    exact this.1
  have hmonoξ : ∀ f ∈ {f | ∃ a ∈ c.Q, a ≠ 0 ∧ f = ((∏ i, c.e i ^ a i : Kˣ) : K)} ∪ Set.range c.y, f ∈ nonUnitsIn ξ :=
    fun f hf => by rw [c.maxl]; exact subset_spanIn _ _ hf
  let S : Set ξ := {x | ∃ a ∈ c.Q, a ≠ 0 ∧ (x : K) = ((∏ i, c.e i ^ a i : Kˣ) : K)}
  let yv : Fin c.c → ξ := fun l => ⟨c.y l, hyξ l⟩
  let Wv : Fin c.d → ξ := fun i => ⟨c.W i, hWξ i⟩
  have hS : ∀ s ∈ S, Ψ s = 0 := by
    rintro s ⟨a, ha, ha0, hs⟩
    exact hΨ0 s (by rw [hs]; exact hmonoξ _ (Or.inl ⟨a, ha, ha0, rfl⟩))
  have hy : ∀ l, Ψ (yv l) = 0 := fun l => hΨ0 _ (hmonoξ _ (Or.inr ⟨l, rfl⟩))
  have hgen : ∀ f : ξ, ∃ a : (Fin c.d → Fin p) → ξ,
      f - ∑ β, (∏ i, Wv i ^ (β i : ℕ)) * a β ^ p ∈ Ideal.span (S ∪ Set.range yv) := by
    intro f
    obtain ⟨a, haξ, ha⟩ := c.res.2.1 f f.2
    refine ⟨fun β => ⟨a β, haξ β⟩, ?_⟩
    have e : ((f - ∑ β, (∏ i, Wv i ^ (β i : ℕ)) * (⟨a β, haξ β⟩ : ξ) ^ p : ξ) : K) =
        (f : K) - ∑ β, (∏ i, c.W i ^ (β i : ℕ)) * a β ^ ringExpChar K := by simp [Wv, p]
    have hmem : ((f - ∑ β, (∏ i, Wv i ^ (β i : ℕ)) * (⟨a β, haξ β⟩ : ξ) ^ p : ξ) : K) ∈
        spanIn ξ ({f | ∃ a ∈ c.Q, a ≠ 0 ∧ f = ((∏ i, c.e i ^ a i : Kˣ) : K)} ∪ Set.range c.y) := by
      rw [e, ← c.maxl]; exact ha
    have h1 := mem_span_of_mem_spanIn (fun f hf => (hmonoξ f hf).1) hmem (SetLike.coe_mem _)
    refine Ideal.span_mono ?_ h1
    rintro x (⟨a, ha, ha0, hx⟩ | ⟨l, hl⟩)
    · exact Or.inl ⟨a, ha, ha0, hx⟩
    · exact Or.inr ⟨l, Subtype.ext hl⟩
  have hkillS : ∀ j, ∀ s ∈ S, Δ j s = 0 := by
    rintro j s ⟨a, ha, ha0, hs⟩
    have hs' : (s : K) = Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.laurentMonomial c.e a := hs
    have := (hspanE _ (hEξ a ha ha0) (by rw [← hs']; exact s.2)).2 j
    have e : s = ⟨Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.laurentMonomial c.e a, by rw [← hs']; exact s.2⟩ := Subtype.ext hs'
    rw [e]; exact this
  have hindΔ : ∀ g : Fin N → L, (∀ f, ∑ j, g j * Δ j f = 0) → g = 0 := by
    intro g hΛ0
    by_contra hg0
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset
      (nonZeroDivisors (MvPowerSeries σ (ResidueField z))) (Finset.univ.image g)
    have hbj := fun j => hb (g j) (Finset.mem_image_of_mem g (Finset.mem_univ j))
    choose μ hμ using hbj
    have hbne : ι (b : MvPowerSeries σ (ResidueField z)) ≠ 0 :=
      fun h => (nonZeroDivisors.ne_zero b.2) (hιinj (by rw [map_zero]; exact h))
    have hμ' : ∀ j, algebraMap _ L (μ j) = algebraMap _ L (b : MvPowerSeries σ (ResidueField z)) * g j :=
      fun j => by rw [hμ j, Algebra.smul_def]
    have hsumμ : ∀ f : z, ∑ j, μ j * derivCoeffSeries H.keep (D j) f = 0 := by
      intro f
      apply hιinj
      have h := hΛ0 (Subalgebra.inclusion (H.le_localization hB) f)
      simp only [hΔincl] at h
      have e2 : algebraMap _ L (∑ j, μ j * derivCoeffSeries H.keep (D j) f) =
          algebraMap _ L (b : MvPowerSeries σ (ResidueField z)) * ∑ j, g j * δ j f := by
        rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, hμ' j]
        simp only [δ, ι]
        ring
      rw [e2, h, mul_zero, map_zero]
    have hμne : μ ≠ 0 := by
      intro h0
      apply hg0
      funext j
      have := hμ' j
      rw [h0, Pi.zero_apply, map_zero] at this
      exact (mul_eq_zero.mp this.symm).resolve_left hbne
    obtain ⟨a, ha, hasum⟩ := exists_ne_zero_sum_mul_constantCoeff_eq_zero μ hμne (fun j f => derivCoeffSeries H.keep (D j) f) hsumμ
    apply ha
    apply hind
    intro f
    have := hasum f
    simpa only [coeff_zero_derivCoeffSeries_of_isConstantCoeffSection H.move] using this
  exact card_independent_derivations_le p Ψ S hS yv Wv hy hgen Δ (fun j => (hΔ j).add) (fun j => (hΔ j).leib) hkillS hindΔ

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GoodnessDescendsFromGenericTranslate
