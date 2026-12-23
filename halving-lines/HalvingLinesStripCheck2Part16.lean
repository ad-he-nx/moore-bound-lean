module

public import HalvingLinesStripData2

@[expose] public section


namespace HalvingLines
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem stripCertificate2_chunk128 : stripCertificateChunkCheck30 2 stripCertificate2 32768 = true := by
  decide +kernel

theorem stripCertificate2_chunk129 : stripCertificateChunkCheck30 2 stripCertificate2 33024 = true := by
  decide +kernel

theorem stripCertificate2_chunk130 : stripCertificateChunkCheck30 2 stripCertificate2 33280 = true := by
  decide +kernel

theorem stripCertificate2_chunk131 : stripCertificateChunkCheck30 2 stripCertificate2 33536 = true := by
  decide +kernel

theorem stripCertificate2_chunk132 : stripCertificateChunkCheck30 2 stripCertificate2 33792 = true := by
  decide +kernel

theorem stripCertificate2_chunk133 : stripCertificateChunkCheck30 2 stripCertificate2 34048 = true := by
  decide +kernel

theorem stripCertificate2_chunk134 : stripCertificateChunkCheck30 2 stripCertificate2 34304 = true := by
  decide +kernel

theorem stripCertificate2_chunk135 : stripCertificateChunkCheck30 2 stripCertificate2 34560 = true := by
  decide +kernel

end HalvingLines
