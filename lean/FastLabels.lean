import Corners
import FastInterval

namespace Rectangles.Fast
open Finset Geometry

abbrev Label := (ℕ × ℕ) × (ℕ × ℕ)

def frame (l : Label) : Frame :=
  ((l.1.1*l.2.1,l.1.2*l.2.1),(l.1.1*l.2.2,l.1.2*l.2.2))

def Proper (l : Label) : Prop :=
  0 < l.1.1 ∧ l.1.1.gcd l.1.2 = 1 ∧ 0 < l.2.1 ∧ 0 < l.2.2

theorem frame_valid {l : Label} (hl : Proper l) : Valid (frame l) := by
  refine ⟨Nat.mul_pos hl.1 hl.2.2.1,Nat.mul_pos hl.1 hl.2.2.2,?_⟩
  simp only [frame]
  ring

theorem frame_gcd {l : Label} (hl : Proper l) :
    (frame l).1.1.gcd (frame l).1.2 = l.2.1 := by
  simp only [frame,Nat.gcd_mul_right,hl.2.1,one_mul]

theorem frame_unique {l r : Label} (hl : Proper l) (hr : Proper r)
    (h : frame l = frame r) : l = r := by
  have hg : l.2.1 = r.2.1 := by rw [← frame_gcd hl,← frame_gcd hr,h]
  simp only [frame,Prod.ext_iff] at h
  have hp := Nat.mul_right_cancel hr.2.2.1 (hg ▸ h.1.1 : l.1.1*r.2.1 = r.1.1*r.2.1)
  have hq := Nat.mul_right_cancel hr.2.2.1 (hg ▸ h.1.2 : l.1.2*r.2.1 = r.1.2*r.2.1)
  have hk := Nat.mul_left_cancel hr.1 (hp ▸ h.2.1 : r.1.1*l.2.2 = r.1.1*r.2.2)
  exact Prod.ext (Prod.ext hp hq) (Prod.ext hg hk)

theorem frame_exists {f : Frame} (hf : Valid f) :
    ∃ l : Label, Proper l ∧ frame l = f := by
  rcases f with ⟨⟨a,b⟩,⟨d,c⟩⟩
  obtain ⟨ha,hd,he⟩ := hf
  change 0 < a at ha
  change 0 < d at hd
  change a*c = b*d at he
  let g := a.gcd b
  let p := a/g
  let q := b/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have hap : p*g = a := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have hbq : q*g = b := Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
  have hp : 0 < p := Nat.pos_of_mul_pos_right (show 0 < p*g by rwa [hap])
  have hc : p.Coprime q := Nat.coprime_div_gcd_div_gcd hg
  have he' : p*c = q*d := by
    apply Nat.mul_right_cancel hg
    calc
      _ = p*g*c := by ring
      _ = q*g*d := by rw [hap,hbq,he]
      _ = _ := by ring
  have hdv : p ∣ d := hc.dvd_of_dvd_mul_left (by rw [← he']; exact dvd_mul_right _ _)
  obtain ⟨k,hdk⟩ := hdv
  have hk : 0 < k := Nat.pos_of_mul_pos_left (show 0 < p*k by rwa [← hdk])
  have hck : q*k = c := by
    apply Nat.mul_left_cancel hp
    rw [he',hdk]
    ring
  exact ⟨((p,q),(g,k)),⟨hp,hc,hg,hk⟩,by simp [frame,hap,hbq,← hdk,hck]⟩

def labels (N : ℕ) : Finset Label :=
  (((pos N) ×ˢ (insert 0 (pos N))) ×ˢ (pos N ×ˢ pos N)).filter
    (fun l => l.1.1.gcd l.1.2 = 1)

theorem labels_iff {N : ℕ} {l : Label} :
    l ∈ labels N ↔ Proper l ∧ l.1.1 ≤ N ∧ l.1.2 ≤ N ∧ l.2.1 ≤ N ∧ l.2.2 ≤ N := by
  simp only [labels,Proper,mem_filter,mem_product,mem_insert,mem_pos]
  omega

theorem labels_cover {n : ℕ} {l : Label} {t : Pair} (hl : Proper l)
    (ht : t ∈ places n (frame l)) : l ∈ labels (n-1) := by
  rw [labels_iff]
  have hp : 1 ≤ l.1.1 := hl.1
  have hg : 1 ≤ l.2.1 := hl.2.2.1
  have ha := Nat.mul_le_mul_right l.2.1 hp
  have hb := Nat.mul_le_mul_right l.2.2 hp
  have hc := Nat.mul_le_mul_left l.1.1 hg
  have hd := Nat.mul_le_mul_left l.1.2 hg
  rw [one_mul] at ha hb
  rw [mul_one] at hc hd
  simp only [places,width,Geometry.height,frame,mem_product,mem_range] at ht
  exact ⟨hl,by omega⟩

#print axioms frame_unique
#print axioms frame_exists
end Rectangles.Fast
