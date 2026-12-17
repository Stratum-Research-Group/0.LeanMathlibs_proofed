import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.LogChartNormalizedBlowup
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolytopeMonoidSaturation.SaturationOfAdjoin
import Desingularization.SemistableReduction.LevelModels.PolytopeMonoid.GeneratorSaturation
import Desingularization.SemistableReduction.LevelModels.PolytopeMonoid.GordanLemma
open scoped BigOperators NNReal Classical

universe u
namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids

variable {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb}

private def divSubToValuedField (L : DiscreteSubfieldOver g B) {r : ℕ} (q0 q : L.E × (Fin r → ℤ)) : g.Eb × (Fin r → ℤ) := (((q.1 / q0.1 : L.E) : g.Eb), q.2 - q0.2)

private theorem injective_shiftByBasePoint (L : DiscreteSubfieldOver g B) {r : ℕ} {q0 : L.E × (Fin r → ℤ)} (hq0 : q0.1 ≠ 0) : Function.Injective (divSubToValuedField L q0) := by
  intro a b h
  have h1 : (a.1 / q0.1 : L.E) = b.1 / q0.1 := Subtype.ext (congrArg Prod.fst h)
  have h2 : a.2 - q0.2 = b.2 - q0.2 := congrArg Prod.snd h
  exact Prod.ext ((div_left_inj' hq0).1 h1) (sub_left_inj.1 h2)

private theorem memSumDifferences_of_generatedByPolytopeMonoidAnd (L : DiscreteSubfieldOver g B) {r m : ℕ} (t : Fin m → Fin r → g.Ebˣ) (T : Finset (L.E × (Fin r → ℤ))) (q0 : L.E × (Fin r → ℤ))
    (hT : ∀ q ∈ T, q.1 ≠ 0) (hq0 : q0.1 ≠ 0) (x : L.E × (Fin r → ℤ)) (h : GeneratedByPolytopeMonoidAnd g.vE t (T.image (divSubToValuedField L q0)) ((x.1 : g.Eb), x.2)) :
    MemSumDifferences L t T q0 x := by
  obtain ⟨n, p, hp, h1, h2⟩ := h
  rw [Finset.prod_image (fun a _ b _ hab => injective_shiftByBasePoint L hq0 hab)] at h1
  rw [Finset.sum_image (fun a _ b _ hab => injective_shiftByBasePoint L hq0 hab)] at h2
  have hPr0 : (∏ q ∈ T, (q.1 / q0.1) ^ n (divSubToValuedField L q0 q) : L.E) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun q hq => pow_ne_zero _ (div_ne_zero (hT q hq) hq0)
  have hPrc : ((∏ q ∈ T, (q.1 / q0.1) ^ n (divSubToValuedField L q0 q) : L.E) : g.Eb) = ∏ q ∈ T, (divSubToValuedField L q0 q).1 ^ n (divSubToValuedField L q0 q) := by
    simp only [divSubToValuedField]; push_cast; rfl
  have hPr0' : (∏ q ∈ T, (divSubToValuedField L q0 q).1 ^ n (divSubToValuedField L q0 q) : g.Eb) ≠ 0 := by
    rw [← hPrc]; exact fun h => hPr0 (Subtype.ext h)
  refine ⟨(x.1 / ∏ q ∈ T, (q.1 / q0.1) ^ n (divSubToValuedField L q0 q), p.2), ?_, fun q => n (divSubToValuedField L q0 q), (div_mul_cancel₀ _ hPr0).symm, h2⟩
  show (((x.1 / ∏ q ∈ T, (q.1 / q0.1) ^ n (divSubToValuedField L q0 q) : L.E) : g.Eb), p.2) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid g.vE t
  have h3 : ((x.1 / ∏ q ∈ T, (q.1 / q0.1) ^ n (divSubToValuedField L q0 q) : L.E) : g.Eb) = p.1 := by
    rw [Subfield.coe_div, hPrc]
    dsimp only at h1
    rw [h1, mul_div_cancel_right₀ _ hPr0']
  rw [h3]; exact hp

theorem polytopeCutDichotomy (L : DiscreteSubfieldOver g B) : PolytopeCutDichotomy L := by
  intro r m t T q0 hm hT hq0
  have : IsAlgClosed g.Eb := g.ground.1
  have hcut := saturationAdjoinIsPolytopeMonoid_of_isAlgClosed g.vE polytopeMonoidFinitelyGenerated saturationOfGeneratorsIsPolytopeMonoid
  have hS' : ∀ s ∈ T.image (divSubToValuedField L q0), s.1 ≠ 0 := by
    intro s hs
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hs
    exact fun h => div_ne_zero (hT q hq) hq0 (Subtype.ext h)
  by_cases hno : ∀ c : g.Eb, GeneratedByPolytopeMonoidAnd g.vE t (T.image (divSubToValuedField L q0)) (c, 0) → g.vE c ≤ 1
  · right
    obtain ⟨m', t', hm', h⟩ := hcut r m t _ hm hS' hno
    refine ⟨m', t', hm', ?_, ?_, ?_⟩
    · intro q hq
      exact (h _).2 ⟨1, one_pos, fun _ => 0, ((q.1 : g.Eb), q.2), hq, by simp, by simp⟩
    · intro q hq
      have hmem : divSubToValuedField L q0 q ∈ T.image (divSubToValuedField L q0) := Finset.mem_image_of_mem _ hq
      refine (h (divSubToValuedField L q0 q)).2 ⟨1, one_pos, fun x => if divSubToValuedField L q0 q = x then 1 else 0, (1, 0), one_mem_polytopeMonoid, ?_, ?_⟩
      · dsimp only
        rw [Finset.prod_pow_boole, if_pos hmem, pow_one, one_mul]
      · dsimp only
        simp only [ite_smul, one_smul, zero_smul]
        rw [Finset.sum_ite_eq, if_pos hmem, zero_add]
    · intro x hx
      obtain ⟨N, hN, hg⟩ := (h _).1 hx
      exact ⟨N, hN, memSumDifferences_of_generatedByPolytopeMonoidAnd L t T q0 hT hq0 (x.1 ^ N, N • x.2) (by simpa using hg)⟩
  · left
    obtain ⟨c, hc'⟩ := not_forall.1 hno
    obtain ⟨⟨n, p, hp, h1, h2⟩, hc''⟩ := Classical.not_imp.1 hc'
    have hc : 1 < g.vE c := not_le.1 hc''
    dsimp only at h1 h2
    have hc0 : c ≠ 0 := by
      rintro rfl; rw [map_zero] at hc; exact absurd hc (by simp)
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (g.vE L.ϖ)⁻¹ hc
    refine ⟨1, one_pos, memSumDifferences_of_generatedByPolytopeMonoidAnd L t T q0 hT hq0 _ ⟨fun s => N * n s, ((L.ϖ⁻¹ / c ^ N) * p.1 ^ N, N • p.2), ?_, ?_, ?_⟩⟩
    · refine integral_mul_mem_polytopeMonoid (pow_mem_polytopeMonoid hp N) ?_
      rw [map_div₀, map_inv₀, map_pow]
      exact div_le_one_of_le₀ hN.le zero_le
    · show (((L.subfieldUniformizer⁻¹ ^ 1 : L.E) : L.E) : g.Eb) = _
      have e1 : (((L.subfieldUniformizer⁻¹ ^ 1 : L.E) : L.E) : g.Eb) = L.ϖ⁻¹ := by rw [pow_one]; rfl
      rw [e1]
      simp only [pow_mul']
      rw [Finset.prod_pow, mul_assoc, ← mul_pow, ← h1, div_mul_cancel₀ _ (pow_ne_zero _ hc0)]
    · show (0 : Fin r → ℤ) = _
      simp only [mul_smul]
      rw [← Finset.smul_sum, ← smul_add, ← h2, smul_zero]

end Desingularization.SemistableReduction.LevelIdeals
