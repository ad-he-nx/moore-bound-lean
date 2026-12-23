module

public import HalvingLinesStripData1

@[expose] public section


namespace HalvingLines
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem stripCertificate1_chunk0 : stripCertificateChunkCheck30 1 stripCertificate1 0 = true := by
  decide +kernel

theorem stripCertificate1_chunk1 : stripCertificateChunkCheck30 1 stripCertificate1 256 = true := by
  decide +kernel

theorem stripCertificate1_chunk2 : stripCertificateChunkCheck30 1 stripCertificate1 512 = true := by
  decide +kernel

theorem stripCertificate1_chunk3 : stripCertificateChunkCheck30 1 stripCertificate1 768 = true := by
  decide +kernel

theorem stripCertificate1_chunk4 : stripCertificateChunkCheck30 1 stripCertificate1 1024 = true := by
  decide +kernel

theorem stripCertificate1_chunk5 : stripCertificateChunkCheck30 1 stripCertificate1 1280 = true := by
  decide +kernel

theorem stripCertificate1_chunk6 : stripCertificateChunkCheck30 1 stripCertificate1 1536 = true := by
  decide +kernel

theorem stripCertificate1_chunk7 : stripCertificateChunkCheck30 1 stripCertificate1 1792 = true := by
  decide +kernel

end HalvingLines
