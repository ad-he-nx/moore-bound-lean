module

public import HalvingLinesStripData0

@[expose] public section


namespace HalvingLines
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem stripCertificate0_chunk0 : stripCertificateChunkCheck30 0 stripCertificate0 0 = true := by
  decide +kernel

theorem stripCertificate0_chunk1 : stripCertificateChunkCheck30 0 stripCertificate0 256 = true := by
  decide +kernel

theorem stripCertificate0_chunk2 : stripCertificateChunkCheck30 0 stripCertificate0 512 = true := by
  decide +kernel

theorem stripCertificate0_chunk3 : stripCertificateChunkCheck30 0 stripCertificate0 768 = true := by
  decide +kernel

theorem stripCertificate0_chunk4 : stripCertificateChunkCheck30 0 stripCertificate0 1024 = true := by
  decide +kernel

theorem stripCertificate0_chunk5 : stripCertificateChunkCheck30 0 stripCertificate0 1280 = true := by
  decide +kernel

theorem stripCertificate0_chunk6 : stripCertificateChunkCheck30 0 stripCertificate0 1536 = true := by
  decide +kernel

theorem stripCertificate0_chunk7 : stripCertificateChunkCheck30 0 stripCertificate0 1792 = true := by
  decide +kernel

end HalvingLines
