import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ValuationRingExtensions.CyclicExtension
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.HenselizationRoot
open Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.TameExtensionCompatibility

def MemLocalUniformizationSetting (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) {r s : ℕ}
    (x : Fin r → Ω) (W : Fin s → Ω) (θ : Ω) (F' : IntermediateField C Ω) : Prop :=
  ∃ (N : ℕ) (x' : Fin r → Ω) (θ' : Ω), IsTamelyRamified p N w C x W θ x' θ' ∧
    (F' : Set Ω) = henselization w (grothendieckGroup C x' W θ')

def henselizationEquiv (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) : Prop :=
  p.Prime → LocalUniformizationSetting p w C → ∀ L F' : IntermediateField C Ω, (F' : Set Ω) = henselization w L → GaloisGroupEquivCyclic w F'

def direction (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) : Prop :=
  p.Prime → LocalUniformizationSetting p w C → ∀ (r s : ℕ) (x : Fin r → Ω) (W : Fin s → Ω) (θ : Ω), IsSemistableShape w C x W θ →
    ∀ F1 F2 : IntermediateField C Ω, MemLocalUniformizationSetting p w C x W θ F1 → MemLocalUniformizationSetting p w C x W θ F2 →
      ∃ F3 : IntermediateField C Ω, MemLocalUniformizationSetting p w C x W θ F3 ∧ F1 ≤ F3 ∧ F2 ≤ F3

def divisor (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) : Prop :=
  p.Prime → LocalUniformizationSetting p w C → ∀ (r s : ℕ) (x : Fin r → Ω) (W : Fin s → Ω) (θ : Ω), IsSemistableShape w C x W θ →
    ∀ F1 : IntermediateField C Ω, MemLocalUniformizationSetting p w C x W θ F1 → ∀ n : ℕ, ¬ p ∣ n → ∀ a ∈ F1,
      ∃ F3 : IntermediateField C Ω, MemLocalUniformizationSetting p w C x W θ F3 ∧ ∃ b ∈ F3, w b ^ n = w a

def residueMap (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) : Prop :=
  p.Prime → LocalUniformizationSetting p w C → ∀ (r s : ℕ) (x : Fin r → Ω) (W : Fin s → Ω) (θ : Ω), IsSemistableShape w C x W θ →
    ∀ F1 : IntermediateField C Ω, MemLocalUniformizationSetting p w C x W θ F1 → ∀ G : Polynomial Ω, G.Monic →
      (∀ i, G.coeff i ∈ F1 ∧ w (G.coeff i) ≤ 1) → ∀ t, G.eval t = 0 → w ((derivative G).eval t) = 1 →
      ∃ F3 : IntermediateField C Ω, MemLocalUniformizationSetting p w C x W θ F3 ∧ ∃ c ∈ F3, w (t - c) < 1

theorem uniformizer_mem_baseField (p : ℕ) {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0} {C : Subfield Ω} {r s : ℕ}
    {x : Fin r → Ω} {W : Fin s → Ω} {θ : Ω} (hsh : IsSemistableShape w C x W θ) (F : IntermediateField C Ω)
    (hF : (F : Set Ω) = henselization w (grothendieckGroup C x W θ)) : MemLocalUniformizationSetting p w C x W θ F :=
  ⟨1, x, θ, ⟨one_pos, Nat.coprime_one_left p, fun _ => pow_one _, hsh, subset_rfl⟩, hF⟩

theorem coeff_mem_of_finite {Ω : Type u} [Field Ω] [DecidableEq Ω] {C : Subfield Ω} (F' : IntermediateField C Ω)
    (G : Polynomial Ω)
    (h : (↑((Finset.range (G.natDegree + 1)).image G.coeff) : Set Ω) ⊆ F') (n : ℕ) :
    G.coeff n ∈ F' := by
  by_cases hn : n < G.natDegree + 1
  · exact h (Finset.mem_coe.2 (Finset.mem_image.2 ⟨n, Finset.mem_range.2 hn, rfl⟩))
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; exact F'.zero_mem

theorem exists_root_of_isSimpleRoot (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω)
    (hi : henselizationEquiv p w C) (hd : direction p w C) (hv : divisor p w C) (hr : residueMap p w C) :
    ResidueFieldCompatible p w C := by
  classical
  intro hp hS r s x W θ F hsh hF
  let fam : {F' : IntermediateField C Ω // MemLocalUniformizationSetting p w C x W θ F'} → IntermediateField C Ω :=
    fun i => i.1
  have hdir : Directed (· ≤ ·) fam := fun i j => by
    obtain ⟨F3, h3, h1, h2⟩ := hd hp hS r s x W θ hsh i.1 j.1 i.2 j.2
    exact ⟨⟨F3, h3⟩, h1, h2⟩
  have : Nonempty {F' : IntermediateField C Ω // MemLocalUniformizationSetting p w C x W θ F'} :=
    ⟨⟨F, uniformizer_mem_baseField p hsh F hF⟩⟩
  set E : IntermediateField C Ω := ⨆ i, fam i with hE
  have hmemE : ∀ a, a ∈ E → ∃ i, a ∈ fam i := fun a ha => by
    rw [← SetLike.mem_coe, hE, IntermediateField.coe_iSup_of_directed hdir, Set.mem_iUnion] at ha
    exact ha
  have hle : ∀ i, fam i ≤ E := fun i => le_iSup fam i
  have hfin : ∀ S : Finset Ω, (↑S : Set Ω) ⊆ E → ∃ i, (↑S : Set Ω) ⊆ fam i := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; exact ⟨⟨F, uniformizer_mem_baseField p hsh F hF⟩, by simp⟩
    | insert a S ha ih =>
      intro hS'
      rw [Finset.coe_insert, Set.insert_subset_iff] at hS'
      obtain ⟨i, hi'⟩ := ih hS'.2
      obtain ⟨j, hj⟩ := hmemE a hS'.1
      obtain ⟨k, hik, hjk⟩ := hdir i j
      refine ⟨k, ?_⟩
      rw [Finset.coe_insert, Set.insert_subset_iff]
      exact ⟨hjk hj, fun b hb => hik (hi' hb)⟩
  have hpoly : ∀ G : Polynomial Ω, (∀ n, G.coeff n ∈ E) → ∃ i, ∀ n, G.coeff n ∈ fam i := by
    intro G hG
    obtain ⟨i, hi'⟩ := hfin ((Finset.range (G.natDegree + 1)).image G.coeff) (by
      intro c hc
      obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hc)
      exact hG n)
    exact ⟨i, coeff_mem_of_finite (fam i) G hi'⟩
  have hiso : GaloisGroupEquivCyclic w E := by
    intro a b ha hb
    set Q : Polynomial Ω := (minpoly E a).map (algebraMap E Ω) with hQ
    obtain ⟨i, hQi⟩ := hpoly Q (fun n => by rw [hQ, coeff_map]; exact (minpoly E a).coeff n |>.2)
    have hQm : Q.Monic := (minpoly.monic ha).map _
    have hlift : Q ∈ Polynomial.lifts (algebraMap (fam i) Ω) :=
      (Polynomial.lifts_iff_coeff_lifts Q).2 fun n => ⟨⟨Q.coeff n, hQi n⟩, rfl⟩
    obtain ⟨q, hqQ, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hlift hQm
    have haQ : Q.eval a = 0 := by rw [hQ, eval_map_algebraMap, minpoly.aeval]
    have hai : IsIntegral (fam i) a := ⟨q, hqm, by rw [← eval_map, hqQ, haQ]⟩
    have hdvd : minpoly E a ∣ (minpoly (fam i) a).map (inclusion (hle i)).toRingHom :=
      minpoly.dvd E a (by
        rw [aeval_def, eval₂_map]
        have : (algebraMap E Ω).comp (inclusion (hle i)).toRingHom = algebraMap (fam i) Ω := rfl
        rw [this, ← aeval_def, minpoly.aeval])
    have hb' : aeval b (minpoly (fam i) a) = 0 := by
      obtain ⟨g, hg⟩ := hdvd
      have h2 : aeval b ((minpoly (fam i) a).map (inclusion (hle i)).toRingHom) = 0 := by
        rw [hg, map_mul, hb, zero_mul]
      rw [aeval_def, eval₂_map] at h2
      have : (algebraMap E Ω).comp (inclusion (hle i)).toRingHom = algebraMap (fam i) Ω := rfl
      rwa [this, ← aeval_def] at h2
    obtain ⟨N, x', θ', -, hF'⟩ := i.2
    exact hi hp hS _ (fam i) hF' a b hai hb'
  refine ⟨E, hle ⟨F, uniformizer_mem_baseField p hsh F hF⟩, hiso, ?_, ?_, ?_⟩
  · intro n hn a ha
    obtain ⟨i, hai⟩ := hmemE a ha
    obtain ⟨F3, h3, b, hb, hbw⟩ := hv hp hS r s x W θ hsh i.1 i.2 n hn a hai
    exact ⟨b, hle ⟨F3, h3⟩ hb, hbw⟩
  · intro G hG hc t ht hdt
    obtain ⟨i, hGi⟩ := hpoly G fun n => (hc n).1
    obtain ⟨F3, h3, c, hcF, hcw⟩ :=
      hr hp hS r s x W θ hsh i.1 i.2 G hG (fun n => ⟨hGi n, (hc n).2⟩) t ht hdt
    exact ⟨c, hle ⟨F3, h3⟩ hcF, hcw⟩
  · intro S hS
    obtain ⟨i, hi'⟩ := hfin S hS
    obtain ⟨N, x', θ', hT, hF'⟩ := i.2
    exact ⟨N, x', θ', i.1, hT, hF', hi', hle i⟩

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.HenselizationRoot
